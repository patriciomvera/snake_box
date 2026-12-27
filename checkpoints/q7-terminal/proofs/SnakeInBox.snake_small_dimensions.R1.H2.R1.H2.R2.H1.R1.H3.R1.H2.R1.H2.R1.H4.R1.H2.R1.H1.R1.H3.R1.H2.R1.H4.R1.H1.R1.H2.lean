import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (leaf 58638879653990817760051331) (.fork (leaf 37933755179011) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))))) (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271621))) (.fork (leaf 40133852274697) (.fork (leaf 79791760605864921497911300) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 7379454313395251101828))) (.fork (leaf 7379454317793767399558) (.fork (leaf 41232558546947) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (leaf 24740957921293) (.fork (leaf 24740957888517) (leaf 42334217805837)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 82209907356971112272592904) (leaf 7674638256168252850316))) (.fork (leaf 7674638256168252850312) (.fork (leaf 85222151577731) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46731190509587)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 117108257235091) (.fork (leaf 117108257235077) (leaf 7822122132367603810436))) (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)))) (.fork (.fork (leaf 1237015) (.fork (leaf 47830836387863) (leaf 87421443301523))) (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 100615985488019) (.fork (leaf 118209782210711) (leaf 1253401))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107194376) (leaf 119307817394327)))) (.fork (.fork (leaf 119309428072601) (.fork (leaf 119309428007049) (leaf 6789122479188201341064))) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (leaf 32437673631771) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (leaf 6862900449933387776138) (.fork (leaf 8043618171440365453450) (leaf 85835946946058649289785356))) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 122606352326807) (leaf 122606218076303))) (.fork (leaf 122606218043535) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)))) (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 18144022470681))) (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 18143888220177)))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 91820295217283))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 1351717)))) (.fork (.fork (leaf 29140078338083) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 125906229436579) (.fork (leaf 125906229436549) (leaf 6641602578041397330052)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412526040113757855906) (.fork (leaf 8412526040113757855876) (leaf 1368103))) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (leaf 58827026571307) (.fork (leaf 58826892337187) (leaf 58827831877675))))) (.fork (.fork (.fork (leaf 6862972516324592599178) (.fork (leaf 8633913990596238000266) (leaf 1417261))) (.fork (leaf 26941055131661) (.fork (leaf 26941055082509) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (leaf 1433647) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 131403519221931) (.fork (leaf 97318524477583) (leaf 131403519221927))) (.fork (leaf 131403384938639) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 26941189365777))))) (.fork (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (leaf 62125695672337) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 8855234388183685070992) (leaf 8855301943827363070096))) (.fork (leaf 1466419) (.fork (leaf 63225878454323) (leaf 63225475784739)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225475784723) (.fork (leaf 133602945179827) (leaf 133602945163427))) (.fork (leaf 133602945163411) (.fork (leaf 1482805) (leaf 31339638579221)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 103916265447589) (.fork (leaf 9002839869819446395028) (leaf 101717107957911))) (.fork (leaf 101717107859607) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 136901614297269))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 9150449853405299277976))) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 1548349))) (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221977629)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (leaf 68723570745373) (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)))) (.fork (.fork (leaf 9298010295745849426076) (.fork (leaf 35738356244527) (leaf 69823350956091))) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (leaf 140200551768223) (.fork (leaf 1581121) (leaf 96718788228421268288241712)))))) (.fork (.fork (.fork (.fork (leaf 96718788228420168508112928) (.fork (leaf 106115557171377) (leaf 9445602264933327044768))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 70))) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807)))) (.fork (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 15503777927)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 119310502125765)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271))) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 13758980235)))) (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (leaf 70730204155725631133859978) (.fork (leaf 42336231399437) (leaf 59929625469003)))))) (.fork (.fork (.fork (.fork (leaf 121510062301387) (.fork (leaf 130305886871749) (leaf 130305886871693))) (.fork (leaf 44535523139655) (.fork (leaf 43435743043599) (leaf 1712209)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (leaf 101553310987325458780586000) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737))) (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 8265082710607389065360)))) (.fork (.fork (leaf 63227757764691) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 8043744303020015894674)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002018649834291348))) (.fork (leaf 122610110881991) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))) (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (leaf 53332555816989) (.fork (leaf 53332555767837) (leaf 53332555702301)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 139103322218715))) (.fork (leaf 139103053766869) (.fork (leaf 139103322218709) (leaf 139103322218701)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (leaf 69825498701855) (.fork (leaf 140202833862875) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 8265145767599913156766) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))))) (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212121) (leaf 123709890896033))) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 131407277777095))) (.fork (leaf 128108608413863) (.fork (leaf 127008828350631) (leaf 131407143297191)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 9150666052579048063144))) (.fork (leaf 8855486620552901755048) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))) (.fork (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 9224444023324234498218)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 62129722712109) (leaf 59930565189677))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 132507057873125))) (.fork (leaf 139104396091627) (.fork (leaf 139104127639781) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 139104127590605) (.fork (leaf 8855504637150434525356) (leaf 1957999)))) (.fork (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574767))) (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485231))) (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))) (.fork (.fork (leaf 9372026984762097385646) (.fork (leaf 1974385) (leaf 62129856913457))) (.fork (leaf 70926084153393) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (leaf 132507192107217) (.fork (leaf 132507192107185) (leaf 132507191877809)))) (.fork (.fork (leaf 9445818464107210014896) (.fork (leaf 9445818464107209818288) (leaf 9445818463007429755056))) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))) (.fork (.fork (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (leaf 68727329415221) (.fork (leaf 64329148571701) (leaf 64329148440629))))) (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (leaf 134706483732693) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 69826975260759)))))) (.fork (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (leaf 69827377979507) (.fork (leaf 68727732068411) (leaf 69827243696187)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 2072701)))) (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))))) (.fork (.fork (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889))))) (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 3195139) (leaf 3219847))) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326217) (.fork (leaf 3457297) (leaf 3490073))) (.fork (leaf 3522841) (.fork (leaf 3375389) (leaf 3391773)))) (.fork (.fork (leaf 3440925) (.fork (leaf 3490077) (leaf 3522845))) (.fork (leaf 3490079) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3408175))) (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3375413)))) (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359035)))))) (.fork (.fork (.fork (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723))) (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935)))) (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3342661))) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3244369))) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539285) (.fork (leaf 3408225) (leaf 3440993))) (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (leaf 3539297) (.fork (leaf 3391845) (leaf 3424613))) (.fork (leaf 3457381) (.fork (leaf 3457387) (leaf 3408241))))) (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (leaf 3252619) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3506553) (leaf 3539321))) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))))) (.fork (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3506557))) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791))) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 1138823) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (leaf 11678048302) (.fork (leaf 12886007872) (leaf 17046757502)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 12886040640) (.fork (leaf 15033524320) (leaf 92368640737296)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 102264245534736) (leaf 139647641436176))) (.fork (leaf 92369177608216) (.fork (leaf 116558433779736) (leaf 92369580261406)))) (.fork (.fork (leaf 116558836432926) (.fork (leaf 125354929586206) (leaf 138549069316126))) (.fork (leaf 95668786282536) (.fork (leaf 102265856147496) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (leaf 105564793733166) (.fork (leaf 123156980039726) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 138550143057966) (.fork (leaf 123157785346106) (leaf 136351925076026))) (.fork (leaf 138550948364346) (.fork (leaf 123158187999296) (leaf 125357211287616)))) (.fork (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (leaf 139650862661696) (.fork (leaf 123159530176596) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 139652204838996) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨(m.upC 21 0 [20, 23, 5] (by decide)),⟨(m.upC 21 0 [23, 17, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨(m.upC 55 0 [51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨(m.pairC 22 0 31 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,310099059052558,327691245096975,362875617185808,433244361363473,362878838411282,433247582588947,433251877556244,340888606314517,393666775060502,367281180872728,499222576205849,499223113076762,19596021787,23354118172,27649085469,57720213535,62015180832,62015639585,62013018146,178140481753124,195732667797541,160547220000806,195734815412263,477242008440872,512426380529705,442056560644138,512428528144427,512430675628076,477242006474797,512426378563630,58794086449,55033827378,63089512499,63086891060,34536232497912903700534,169343313154103,239718501879864,486040249208889,521223547293754,521223545458747,21745864765,21206896703,32174977212080062009408,490440443531329,477245765029954,490439906529347,490441517404228,486042931925061,490440980271174,490440978436167,525629111111752,512434432610377,508035312357450,525628572143691,525630184984652,521231599505485,552019000922190,525629646016591,31947657296,33021399121,31409672274,31408623699,33021464660,31947067477,31946543190,31945494615,33020809304,33020285017,33019236442,26576785499,22281818204,66311589981,67385331806,65774129247,65773604960,65772556385,67385397346,66311000163,66310475876,66309427301,67384741990,67384217703,67383169128,60940718185,56645750890,302267762492004626020765803,274910391472236,266113224183917,266113223659630,266113222611055,274909317206128,274909315633265,257312834621554,257308539654259,556419732115572,547622564827253,547622564302966,547622563254391,556418657849464,556418657325177,538822176313466,279308438048891,266113761120380,266113760596093,279307900653694,279307900129407,560817778692224,547623101763713,547623101239426,547623100190851,560817241297028,560817240772741,560817239724166,543220758712455,543216463745160,279309511921801,274910926442634,279308972953739,560818852565132,556420268658829,556420268134542,560818315169935,560818314645648,379611858025047785011482770,25962752060549764190503218990452884,3723878398533908715133967536278,275659881476161254932615319,290175846595386507745562776,295012731564574974149791898,3367337155829698736959615799453,23909610725211147210912,2416152738,4026765476,36780085414,38390698152,40538181802,44833149100,3490025646,37853958320,38390829234,41612054708,45907022006,129756600832183,116561923903672,116561923379385,402469848453306,402469311058107,402469310533820,391704363136410020340699325,391706724319651455163306174,33650680691584670011583,394124871286943072905269441,33945864629959086248130,191337842970819,186939257491652,472847183614149,481643276636358,468448598134983,226526510551240,508035851194569,516831944216778,503637265715403,25962752079892577304348280902127821,101210296527,110874169552,37635807919851809476819,305892768649057683332468949,2079954478262363281442927644886,276870726549865660946780376,111947714777,111947911389,110876397791,3060334074553449714211733901536,114094936289,29856974723800339790458176694391010,461828554846805744978694375,473913975381508598435877096,494455678061052546466844906,2535607095586705494856107430124,2060145022143449308805405741293,113021456622,82956423407,116241895664,116243075316,301056917940763964056211702,24989077512599129068293972283920631,85080409585215455019622469322819801342,36750364204313750999299,85080409585223917500413821525277937924,278084965896596592349352198,31288614639056880046344,113023684874,297423793991242605182685452,309521760167592166357209357,28042366043830084112655,2535609505025548435034754519315,478750269027835068952154388,102285480215,3819501137640591641,113022505242,2535609513438380717716632736027,37783417958417406103837,2535592580064073812629827588384,20771653705709708188292620749050150,2535609513438380711120369062183,67797605706495997883648211980384342315,309522645683378482124132652,309522645683378482929439021,301055294375075096216506672,84567036210,3119739471842978618173023195443,309522645683343298557350197,2139382857244862184151906390326,309522645683402684265074999,20771653687573164220604610439745849,309521760131563359674536250,233350725533615477018628412,105505788221,309521760077484981921517887,309521760077451992008266048,170161387157184808187556202357419348293,309522645521242299274334535,111948763464,301056475002715806500065610,4120019211105230444883934449996,309522645611327497235796302,20771653687573016646671820025696596,20771653702081897369456455469699420,37783526058004213338463,111950074208,102284038497,3773381483992414502928971338082,309522645737421677652578659,2535534550296548722723844034916,102820712808,3723878399419406515654096589161,1881880445346907620353327534442,101211345260,46773449806549502104435078530350984275945695023473,34536232493505190302069,297430878405763610013012342,2535609513438380695726400180600,2535609513438380695724521132409,3169281252668854067275066937722,2436495720376259463441191571835,2466273982050450724810612576636,308303240906033336071000445,2535609513438380711117683921278,309522645683349892941975935,302266581756288516842918274,3050406367162458202950262493572,309522645611314291016176005,2535609513438380717717438042502,33650104160455031427464,36602664210315653419403,4159629665732441675994727584141,3179170265135377921183987667342,70456386216624323759461067773664432530,23041728506159402222755218484400531,111946928533,372358007887384040822149527,115170382232,461828554846790351815905690,3367340786149004507199608328603,3050356800613450082208637424029,30992789678531565930422283925426590,1938453072505124126963317885601132298506656,30506011840789780536677421177147810,2436528362258832773967503987108,479958604479581744309408166,70457359891139638563532955323616924073,696975387951878086046353748768250269405610,115168022955,696982703006230821012279327862065770959276,116242682285,3773381483992360453135567294894,25475914766627096899847914417197487,1938453072505124126963317885607733932200369,30830530399284500837764636974944691,84567101877,73112570400034631188710815710216786359,308312981777792938081489336,73112570400034631188710822307286553017,461828407164757958756635070,114097164735,115168154048,2436488466673677722497690833345,195868859424670205243167170,101209379267,3723878398533908688737902825925,116242878918,30830530399284500837764638585557447,3109858930269051490465220039113,28558900489821458297999871284515274,3763492480676610742045980365259,3060299007143878265344639766989,84566512079,2436495720376259463445486866896,115169989073,3119749143249625618192473395667,379621450313938518376616404,23041728506161468258095874416710101,30506011840789780536692826153062870,77103986340849304360926141043612717529,124241644672736649911964044204494490398138194072027,696979375635865440794415236090395400507869,3109780340941191465814249509344,111947452897,3723985993964926174641589588450,36749337333016075899365,3050424501787622185336264856038,2476177510334501825987165655527,114094019048,309522350517430315079471593,461828554846790343225610730,249922448552422044946299815446302036462,29856974723799011120428926998319600,24583548243775866126092999677252087,372366714822651027402134008,116241764857,5397335743342004957008384139956039195459457530,23041728506159402222755220095013371,163514598081719703039442570109407990270,2505885652983098064117668385279]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 213135415387947418831380881979910488716693519652417585952057232231487811146481420183319457245277552514131423811993690201173736656600263086581772162198175014548386482618242127144036099744432999745997372874343967695037053980113856661873110465787820875010328275228583671328569811899949909610731147576071819577117353425040522607950863429228659916563527258113780511058917631947341318703559258691547909523410050608536472435862306627054792059878950553433255083204574079297325751097591260200125491376514915738253390139863699612576131438438322325539662359553551815867975820645170059511322073169413746164058317882400369650553191516975807886519174471784216480925883880808282897886863705299204656564400967616771701578752996492741081965568395214190865599340739605869132983847782348421136848114272975101288114557412887374522924926656362069226645485799832600405523430345399562980065886414928504644959783276719509542848515162473939819113703891981989357112042002673920818889299252452491229605799539766383001804489596231487742724675863079744646256253068352619929387073324314282226973797009415809455344106476365449429376949477017814423394453657740982833288841527832126003532327698715725946458561373140851310002574814867041530009349401970677122650041694943153537915315415564178181657326483942368363198413969862250208388451496160886492766778521763207529224319940846775301885572390073758899339539747578234555512171834445370409092594527846249663200356277155724906430109863521059396497182585592782499807376632983777371724279558427738023895656336370246289324993767785129260658002251245848350877113589180195817304750767269746514964245571386852446385637235703953431342056951305598023565527700042150555537197564584863913065745396839075681260624816504347443777634752412100357596469056235451708207695234471327877436365875070770821330872414420162570955208932704797981586738915294773157492808223922434135138489302261209907404091986954076266339621540012041663847945119792871338779563632365672267704506012921189106801583475315823164768198789576798439564656992814643475618385352726114102153113637578644656495143771727690238239485324982355576261943965587984330092730908707436215009210409312799298410782854149788926675063128466824510249538679573919002282667550683051756228700822458151992166997423637721185935558116701454445998265053713309916505036112410205083612494499658599258439895278413142968906277194513997987928927185881232492335936550601370965253888836798731301963354605112641700243450500785671003304771011238133928616319006871991787998401367856858188867593463324635826116586487853915048759058179278162687238468969614480246284573705873999922123417578116347697844558156880714284107917272248178319960438151956478950653936174150411325575842050653277164303208346870997411014665580724727227172888165349804894557347444850115835298280271121859420887667146708054693457604121281932544566330564922273982126746839613115785373358852388860456116017267512035307194528760420683975469560718521027581623136922526267398450209464088590631157266527084241227962063871632061643663551259525528425763579351616416111620858724547066510220166275980921429045916918618864361305965961054380136163869275771268373382685919780991896444765797508529987979087131900766710596655739890591134607818623994445339787218923149910084402359425342489693073354354627858382008747702908432733940206200569698816831845650009710847315431474764022602174455656367184144454433835609118328085094628480237569452292665296643369115168862903832157655358603673483956035658711942872736493539845337230730032178199875026368532806362521727838744538312824454050140647969329640623617476766273348891580007164135898462076941645118739881039469870569929183933415160656431782017500284731716194436949374235238190862010278760899000826502353721035014713422522526104426647870619935344547482092427474356512993085972142372759950300996903296812266956726047427760148797035603912860026365438278362013599778367154536781962109860877012263219795478656979154910341834185036239616102980012330235341407248268456219764782167763477017756089664222959928108894847331641852776885988105297258258819085031881834822671030126661945919484781010452008748524359831930923482558332982012158951654817151331978612435536003586729667547199181095021568015416035374290517878392808384286785331928493356292135281712168962)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [305893801864919384413311488,2505873560773080458285393646083,34831632655246777520645,3733767407458171298338078069256,680645824944624516937202231289189549871633,32470161148251430588949,2228553225847625515833628430871,114096771610,2436495720376259463439580762651,383168100815253521239532163320635263188547134939370013,168831428945055554463993205817366286882,32321614270791040504360,3763492480381300700669818606121,256314707179050564649095722,3773395996563116707419159269931,459410703171527897864081965,276872350151616307126080047,33060384698677232177713,2466254643221563339705142219314,28558900523671824005096054224491059,2515763782460643896209788113461,2515784337298990650455976317494,301058983453581488350827064,278084522940468074709783098,2218658173032152630233998299707,2466258271770738309985568297532,2218641246004390487587191788094,2278072040624234737382498505279,170161387008599358048277781373330395712,170161387008598150450893989014234468929,170161387157173929478096797224603488834,170161387127454899856350316260863775299,2466254643222374020623417741893,30108185147923100734022,32174472685761461817927,27451601799733551108680,33945143970446965805641,34535655962384952005195,29517817271175069602380,29517817253581004345933,30108185147923906335310,319167042423459685991584336,309522350535479910311268945,406213243949297436000260690,372364058473490014717514323,379621450313938522672108116,3723878398533908715125376586325,454574852247050402700890714,493256788495342665231176283,115168219742,113023029855,109798789729,282920816586794547641848419,282920816586794543883752036,282920816586794551936815717,282920816586794546568106598,282920816586794544420622951,2317687329479020927684914451048,30255578934535570723433,34682797512225863111274,25680894517037350785645,25680894486251025207920,24795342688717003559542,278084522940468083568153207,2525695107773648276458404778617,308312981777792936201654906,32174472685761461916283,696973397598874853089400212353379520746108,664272391165903886098524722651838063972990,85080896313483610685307660605618066048,2416739461273719753907621892739,2436525944407211570107343934085,85080896313483610685307660605617279624,2466254644403037698934866973322,94767059595,373576969906822835255120526,2535592580064181918812093321871,85080409565402373451361176314947867294,77103986340849304360926145442464535199,84415389364680805606876328701983330977,279811905220486822755186768686405522083,291384330143556117121471144,2416730997464582686614689026729,304682365432396758633714346,203121971115918910366683819,10385831797359241744817104956592817,2535534550296548722721964987058,2436545287220307378776486646452,279289906678997778231399094,299846662153940440689709751,2218658173474874488003027538616,82955899579,3060299007143878265346250642108,275659880251032605258060479,2535573237251068082550569996992,2535534551181992440460926030529,309522645737421678457885378,95841587907,3060328028448395935792596390596,2228553227175809090344280789701,3109858921414632362678089487046,26043881727984345999176293940335308,3050424501049698372588841571022,22717170333585195676965467746669263,1125473186273193690495435806302118689965776031868654291,295012731672674566862410455,299849025210844260129280732,1350403942564537833399225782042702287704797,20122596786517113258000764537803490,298634195532335740548813541,19311062657428357257328349210710758,35126023839124121129705,295010370201167567220511468,309522645467170511610942189,25962752060549764262578405214032623,276876482834883922386096882,2228552017806835285577062617844,11419370057883928557015418172918131317833732856,3060342529211758617482721497850,290166990302589734903616251,295009779833293012843762428,3763492480381156550297638572797,58490900147502390790198005455315538687,2416720116099134423836301366016,2139403405589468602703200555777,259947093583189105867264771,309518217906306064357266181,3050424501049752422387882267398,380830377250577804051321608,16771554335425936397353465943846618130168943369,35421784130496021435147,29856964820279730287453196324999949,301058541308287839143498511,1393962083753946968706122509052152420504342,34093618750726335107864,2535602259293131190786664993562,309522645232919560387007260,170161387157184803759653009348942369567,3763492480676610735434146157344,3050424501049698372593137062690,2218658173032098587038469853987,3050424501049698372587767829284,3423140386208715564,73112408130840983329384587631895941934,309521759915285021760066352,188758245887610907264672341348112569139,73112570400034631188710815706995168054,2466267943767591037377671598904,309521759573011450078991161,17525824341162468728607610947965756,261155133526676654541411134,222466703393909317098967872,31288920883831541240642,233349840089919731243094851,1393966071437894677935985379602509270881097,2535609513438380730910772794186,2535592586410672580881959850827,170161387176977338606549291504319599440,24339485792427016597706669793252178,696975391846130435672271264922239427547988,2227012519653604516969650643044061765899093,299849025120701881922098006,24989127097901136677734560738087767,577178715886279451109385750502753301631833,309522645683402684265075546,309520579395774673063285595,36749391391605303513948,305893801954896804196717406,229723357652873638582653796,32617194543530491056997,2515764992124333273786539578214,309522350427382521722147687,1663987281658921707677504770921,2535609513438380704522493203306,2416735833167915194939288621931,305895130138592277502956396,2535609513438380717724418380653,3050406367162404153156858975086,3050387024349290319090063151984,203121970107112593835692913,36306507388855183971187,23041778062448813709110373809427316,23041728506159402168703226862932854,579285906007988436431581652728403278976458865303760303301979673473,10225109599637741990550980380364518357369782053277582627729,20203587744205210467511671060599700,25962742176372263129407868882031510,2099763938661282206735015777176,2505877189469289026185352975257,2535573241236087292592080786330,10323656302032421206964781290136159345626901895274025325475,2228552017807249618943145874340,31288416254140858667943,37488107906052837643182,302267762492004611255800751,493671858133208324219337674613453370904007656660679965088390714292,2228552016921805903403476587446,85080490189924980418096507144166085559,170161387176995477069626962895728022459,1252388662049933446952602922602210836878269,170161387157173927707209366148486534083,309521760131528181208060868,3723878398533872664338930373574,37783490022612004639689,658863766021046400477284489219673850254283,2505882025615091074130676814797,3060342537476944929570284114894,34978125583382422361039,27585225986602111447124855753577425,34387757689040325972946,3179184781248305345582339822548,33832128924828120125821589575046101,3169263123504034417097611056087,2139403405589468602703200949208,33060384707474399073242,1355847134777367443422545482879348780569563,13630789516704225927292148277973981,304677201370982397509276638,2047364698541441415172483304642159219184608,253908023169185270478725872963636597731,4209140012420629508509377401832,3723878398533818590357076349930,2060165573882382757501375615979,251485055405562098671293420,93547479476062880168669620593384549261651953849332,205375867702510262222590531748359705593,85080734083975374691255843334925358074,3050430544645670673623737471996,35422018535405181604862,3050432971794649077610860647423]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 39574438673568852767922945745773847472067683522042741925329716595270443688610666098349175250943280343321540401485439978740085018494571190835323087400549812387922382450624424055191534673650356191843563242516506159276503740565305841436330409649115148385875873484558347827547885138457491086708638086562393516111433404835340093536858898239226822748701284340955826471410143449589861915208072432467862602627641979849221817427093267993541510149555859084519694385753752971718074547630949416668062779415392275257758042887499265236460960423083292131158910171641701932969928311081081011558780148994911238410635284207969646203632003546265278322056285423512250236172492007054486908043667045732947623598437428429004791461990948829323921833069566877661808070738036843097281050651114244642609707266925476557616410808679716859984778914691615495743253700044615522795938484243279523342969820283733867658601297119022818802146113050265269250720320234934069078727539077785599249331811663984293602228386902190097519952487419132847053816191152472110471160171154508549132773840200660382978050169252263319061448362158849516978325761741759981274212770874940150793690278106861749585912981563057084351104511557578878429138755004763290011893096890445821844561030261624231876924814334529062397013786278950144576373771701525151553595807533657098077745981846039820614884000784738944301211222596614392585993870156182152382832453123727476234428468322483821329412142601378328308758925822593917917863449592514187409995259055914427856445300250779755905072228565098971564045518851005106111000794149633889228562348928140284114958809040068614137711876562344806839934531331042411948350600840671636319761134936156678351148621369053246098125530819284634068208809389835156547023774144909981930228935518210448208470425923546995999864719399617445846667707884645923032256022655370607532637689087389351059249662214826220179408203248695833603217648750489685729937825855211553208346434274437875544374484189075673045421251399921518581903727418748022783171262519801489167568477176185984353191774318616164031652669269883197529536585264375218429455677344044588054614414528270450982404129009794760220853116196893356213916947867617315542551846589530068556202919829706595789821546278049681007570630932176407816782289992519511992699569672022324125226321173745180407001420094818317502282742042978862505971102278959328421586945786460990150269877214358781920414540201068910665828138017203455144142303959936040364051816613148636803412774337628600605317279768046740157844584828971487252351239454447200832487843207972971251831275592238467010534341714442382798887565606514241195002058735128308934339444149768917981259657015047331152487423727505476450798652782614529580655373291234175986564018113679333052933476270345884327523008503757237715864492531090586871119026493500089931611357375836493570860660559403431396787187438607823350940717032995082310991333836376812313982866856869483569857604248378526601834107821431861545650562747757327396248153428001954691177399176151461748697075491833568862004995858414682949253462474689807367976162401673927639937338093105510386990578916177240667804922338313445548981854769328258670068505238135186618146446957517464807742065348731071331208071271363439585836609190080047397835760074548578922635735860938510042549625429513015928497622914560154818202610863363180828938458232115368916585386437186741172553653069462289934809313461752750269493211426279721767870056660184909815763715223426025803872428659947194756850931909921145648676072237257220942178064112483211716518941445662549261650256429000448690238314638948687804732771093297904718334521703344652955280107625286587062821224419177742656726984884733778709220093765496735068071275735471553422520683697557442296623292433335100216903291596834020930184341935115537633704692245718914836870435800044419186624622320229533602771902975195234630221218298630764029001078686176)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2297888753102746234897924625413,39881383658228796870685496806610441223,326708294928299440483630191592222973531144,281713661888798176281105421,37783417916627104863246,37783417958408547636239,2188930684470669074485440943121,19960278086147424687330798748308498,459410555597586292834472979,372357417537512892522468372,2535609513881102575493447619605,459410703171527889005483032,513811036672437910421017625,20771653702080126085675614175761438,305891440501511969968034848,1267801730861713414372449489953,2446459694656197445091262075938,170161873895369779399574727617863226403,1267792054142494204109090362408,10304612958345950833597208045687849,10385792185695245956060604315505709,10142205168611741242949953351455791,85080896363065285472934564519535350832,80427705813114802182217774076443366450,85077488393296385530404268844738581558,28042347963452552647739,631639182581701491216328069953291956655178,37340497948865331532875,1225140153967443614695355687809714838312012,170161711725256063757795003500927915085,309521759915322405422928974,1267796893830737750308275655759,372367009952535204732900433,309521760131528175302448211,308304569071606643158717534,3763488851832612035582506210402,20203696714369596246749858442810480,2139381647728746745968543929459,2535609513438380717723344639098,461842574390338157274928253,279811905220486822755186775288039216270,309522645521213707139388559,309522350535468914121020561,11107110618461406980922776284980715780295627934,20284846164652564932834603175613604,31073909396492041102154636983473317,3723878398533872686337485444274,3050387024349236269293706843320,170161711725236725224614057896249136315,3119711666549271614484414108860,295010370147117773816501439,9219996070721983798225603072662782355120187185826428490944,305892768649057673128711361,233349692191672781339006150,1339503611224640976504080513083081382499528,2436499347153718307328715691213,1257864358263297914518566245583,20365847024664450276893813787333843,2822606057120726298712267986132,914746799889189085788320324952079732970709,4050742913983030149891693352150,18243686595566799392792119281109381603924317399,10225313135298424823413528489881269258615703613010203514072,914749459643373729428114477731924622382297,4044268465329162778326707144795460484149817954741842637284587889366234,3367337155829698736953710187740,10385792160306032856728919042069738,631625222361400860412625312357990850499819,5174273821584839267129660755574919706605917420,297429254335577019732661493,10385792160306032874743317551551735,3367314185206000234111855006968,28558900518836120564490359022720250,309522645683327902709421307,64474454409112587928980013229250778366,2109665039205212408040506627328,170161711735153546822488282946142999810,309522645737393088470422787,2535607091896906265157354624260,1393966072005891241042884443167234886735110,309522350427382523064325386,2218658173474928531198555985163,309522645611279106643563789,37635645818847963878691,299838398426777032959726885,1034570063735885040519894489866705799746858,475120244689819433395426603,170161873984513550158314809981844854065,1393966070950968268045935008829224999195964,18661698726688610635425005127275838,20203191565916973827344874234713418,2307781390870665064049204204879,297422908529473087269967184,270826833519922070271464785,2228535091960331296396007839058,309521760167611957566510419,2228552017807249618943146267998,37783526016212301485408,170161873984474864384387088469011469665,2535602251027890870691969635682,84045845298562189888819130682570909738448865990005,93546855033417257203232485104320643388398434456951,2387027685648892163385697047929,155536227617059017223513458184738313594,232138552528357799176181117,309522645737428272843036031,299841940489869561345348992,28485069849815329576321,308307963849053923833484674,17363723554511601278219570327590275,309521760167592156693435780,170161874024146981902586506889259128197,454574852247034997724976518,309513494891216874286912904,18661936446234411703247100628440457,2812717047605735539791866271114,2535607094258377719380438390155,1257893374253856096694876149132,1881891329073755308344841180557,1393966071032206845183851085921427375003022,10385802025136883935279261779662223,10385831787685474004658636735681936,10385792168770284481455795869619601,71786750255154611560057517348058437010,249922448552422045979533720134267868563,128627310138182612593645093906624390137673543357844,20771653702081896955120888212362645,154872425163154432493524769242571085211,9817646992405739255553899744892319,170161387157184809810473328887175845283,10884026937243897532069148304969246812118619558,155536227834943719758981676160710350249,1267801731894731082500184085932,301051014171944261736043950,20771713132868991068224963621426607,29856974740725743986942751649830321,85080409585223917352839868929964545459,64474454409112587928980013229250319796,20771653644047259471552534679918005,20771653687570064482984909050484152,22717259503954093552173531802113466,151545622566535788097112253236117771707,3723878398533872721526152500669,170161387176977343329204037735465358782,1393962083347793628182385701033436276594113,304677201370999989695059394,2515784337299044693651504764357,34978125583383227962822,1990845768713845480738013844935,10884026937243897532080031589239174628882159050,259947093583189105867462091,70455412472758985807693058785398691276,162184396411408589521477348556355540429,309521760131525973862290895,2387027685648766060394690581968,270825063785559854794872273,2515764992124387316982068024786,290170533932934933614171603,24340010752750362258767647353640405,81756933848534357692519516704634181081,203120790380165410545997274,1851340784626054464984206805778353072543195,1677063049808832362910771954400180547753437,15416473547005324375427447540618721,228514431472867653446964706,229723357652880235920856547,24340010752750362510993420037789157,1393966071680818090246857992141511545066990,165508034338067274143306322863960888823,36602664190497867601402,2535592580064181918811824887291,1257898212318335824243342087676,25070019022813980751505098938029566,209362578054967404843230992664718906879]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5079859291748577413324956542641110483912639719085137577898110505164179044678963522395147420205006471694717989356324964118447999922228318650779157348254116231868541308956103261660741270176756313930128419889030485714569244426279824389277008167109575652281884610345984079117827454483126687221769468360461574809241094173240470567081318915758017923164848879657239295353085008962426703095053399323058387846973750592225863699916898922866167116630846274053961719784803103785322127185278270447190765878702999700904047845816594800220649203185532517231869385939327995041449193636299423020210555061952478391512847187577535086335730126960535584907602883348581219773866279008669328184423207111963234240253277184195445421082894464145633074704690289483214701323750462123639137026888443553772770724924463537147323096670942499457509987155518243939335853990004056769535742251477388533544100613551456915134998080432983786478405884157382669652102771980085838620301087566047576916978379857208327174658065653269756796565692446938386111343694119684417312839488008196505124926481132020911521883683516276165873658037824338321164059603670556774540508763733695294583625551932416467608319111601156853410545155791426795041311122035273954433794646310193318360575402126984093491641327702639986092323082171389113973488591349497165592163469928274481416968506782958341821003068213223156277832482851141707898643042043483276113463891363737170064985226341206858002316407103729400124297695272120665001841234148200986198018109492457642790101204754265627080126546122606746050254690345855324237639635714197957165109729235800357887440504345471290403465023222237563204407529383260551774356883438901081923662452817644612835456712930664958744266522880547759096678514736882322952477943136025400688424003886544641284779862316691386433595309322527769784511669829287445534822492559853409350091980534974466103342883284574344478468387403707605466016785361917199000270338811898870193265642331358084986530521823701256954062745766764489727539766587107429408647501571539730873164341924384306253677744270025491732716304558783873815294930860043063913802253200557514338953945942483455508369642594320231699228652177363909622047660201838668804890045563836927593986063692499047218588869686358059253602489152884979453201653648618519338858169639873893503375408569887721720052253764278435858194141990472502573416775919502895175312965449588022867442321015403354715438568941136651190538553570696162645291013797758516327117347521237537713366540259249054154727622231883504911197557579836493762915170132181475898029859460954013843203109118346508235570306460688726868001497579533455813741893458069659933394224226795368035080211410632423931498604259966981511643652099079225505691496138224265036602368881073420014092009948851347284274721039416982984418237414792699733441656267082229081746236551964065193806170532552516622120131949414653379775851481476169052388116989390362502229515229411619455141185560914436441778084203808222658141625635721898455027425499318212107257429134889426841256979383958128602966311053298257486459690346942946545801203393920034946653375900103023306873144069848914416180398932188682777596262377276868199690042440353290770579488032202663731067005688845092743560599184236636480536731316092441046924474224411152098685737850349973026967557044125898223015885831077858597608559692940736460700193524738791559491725470521205950890431242993249626674769035606469349232655330549548590368949248067282171699615710733402204024371049866836021929740497182989627440891565317675717469288875698330323463544090924323645036794821936217691844195607875862517751401885328920105062455835043585942635834351113072502870963302382239101566245951727696161182313706705509828179138228597569717611616972390020200280147826910202274190647852374226109465873151291203638804366204082013720347314177631211492)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1257883703437594990024479643138,29856974723800339592255804840252931,2535534550296548722723575600736,170161874024088945641483228468768184007,84415389364680805607074517873792259890,37634672962157171808059,162183016791570212783332261956053374780,93544535483664793290264618849456763045661939505013,2297888753102746234881818400630,77104392404992857814493172601720215415,549936186327894802680859423265760572118906,1677052415984866083584231499855657979254651,309522350373323932762281853,20771693327044077426245814973634432,297423793991242609478178690,299844891680778949317236611,270825063190952745406732165,19960278077684647973476277436028806,598938176717083698697919056325898242922376,309522645737386494085797769,2139393737577238715814478747530,132938216032259358608332866238706620303,1393966071032157365060455962405020397475734,309521760167556972321347482,1257893368645937763517066942363,80427868191254431186042182980697102238,33751187473852994732888147575347114,2535573241531253205581731501996,309522350283232149005572013,301058541002038669656856494,309521760077513567076325296,295012731564574960190134194,2292222449743672630152914331697530260068277,34156647478486546852604745595623350,33502710378242754942919,3451289532052427757383823632456544142068891587598114391711100246956031]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 92834344654383841627102977645099149727084768162893617619111315612902715581166552153559896318465616363351694235213583610709105181690213336557050931986846265138618125080940057285122627923502670097475560927177156613097301509108336660326689417534613178342827203063627294053286869926352425190971391367042107319979626284258766304252808573817829559940128172238718468042506713787088143635674844292122567491668637431777845562522833130232983160889598978679905370443900596089751352909208679352960280205469299667020041720786035121894079284761204953307017694346345559690235487676146100457871042433745797654614226321087361008852778095487856339111206113816190629943710010850881093312756997266375338977580475977818957071613468223796655997447189226497473368616064174563719385045523087191841150524628750549725750314380376272079252502907852658572133013979756674130807546946287225846604529109557898072355116951339145098482160891374749860011440777328411673297531489749936146725768260951928338517904599787346300356064297560675114065409686544875323279205192858587762099518554357281846523953003716860381815097722823686481603340562029953911377408017414158935098587608953613813984425434618169210915669522692189527965454814455531452669451662329598473110249594897906741936580154093936469684934381746737907527323296849847115048579097339430235724082550400050010510012693865874403801704595883987288456868605779822467906547923646178675841414758443727616093075310803731465220390508256915299869036684327156589048797173082011286641003224471607731161074119504731407424956399430094746931455363588104235640048175895717309307127647093792468082211325110084046954089988912704846587048693946233675258997333896140783272848744449064104374156876575920039993490637408610429174022823014946772245771969821122340033206686605388724762419105509850390713172376462076681798412412718467105958197305875761724907124672516197134970469778668846108370052171854340445168592400738335206060614933336552504695154021411441149589687115133041152588213905863736598547386163597521915027559178162250714156295217278836645647142810120577648740575994266059550703849344473378094999457116736670826625837745149762661270837371269860885843891196863577540211101888897240390520867986142424312598157492290182382202222185499174117158641088889959579281521854921937339749080803525605048039759726360976149777431822268772105804858017380675102707936586733227817759018098144995138366229128309219333770234015374285079186858544482875516134149420629395028700504694185788381517110245731195718135491949107182724698392690027469876165712819670391226078294064658469887907965746431155578686337137823037666171411532542289150892640158606499216406794729584486515551803614149102847132172560758354248735696419978514978186103118519262049820896763864577455001891502339469358648022345530174197772991100382414407514882348534751339139291461637391463010134634322514894459847444129549875554254468709205378896285530525479379951757786000324973856813085753956)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [421299990822790441882755055905315264726105630274027723801299425341,3451289534462810303843289816132970985542287213857343226272734436563124,290168320431994189867555006,34535655960183508998335,290170534095326230542194880,304677644146914154834729153,304677201370999989695060162,232141652194122239212689603,304677201370947185488074955,13630789516704225927292148277975259,479968344648700631291533534,111663751971966987740332351678644132066,210377886208024209373010147,152215023827184312238058231641702209764,297424236713100378507417829,309513494891214673652783342,10385792149422749001145461331368179,46493614576192360084941048213742518521359714178478774825407685527807498486,170161387127416214229888441160540887339,7699760491989922024850794885890482004863099836956261816621,228514431472867653446965550,664272391165903889725302217531119676823855,212686865038518680231668419382079166768,75110144357079076757814538012160071986,14317993181539353075108843284570720376313387315,75533640721094802847192556043067528715555358066056185405577524,75533640721094802847192556043067568333264573338774775142455605,143572851384055723412567124454508992828,170161387127416214230014561741316561223,270824178864266266725849417,2387027691404276312182170589518,170161873984474864384369074070501988687,276876482852898336198138192,379611415068972046080710993,309522350535453520957970770,10385792185696278973728732050397523,9168649467737186072363105460230486,10304612958345951031786379854616919,9817854989305323973027599137675608,67130557571836499440585700758889470297,279812310759717196690323006113727813978,1393962083753352669225348157814283902818655,93547211562161028175344414271512174780365220518248,3050430545678850488929169840498,128285918066809520946887028202214562165,73112570400034631041100810131044079990,309521759789248006552525177,7870416797987819178001300456380794,1257849847316485728441354590589,20771713137714434443760168842041729,320390136459569580230318466,111663427720855531219505499799254342020,309522645683327904588470661,36602375933722696128903,309521760077517965122771337,309521760077478384851753355,30107896884560523598220,33945864616756353702287,1306842482686674560739539740471879649368466,36750364191111018453397,36454369571818324629911,228514431472735712051632537,305893801954967172131592606,309521760077504773130819999,23041778044314926414897535674620320,34536232493505190304162,2466254643222392035027027499427,766340221563206829940380081576651560413579825017788839,20771653705711035615192017739717036,305895277352188710889986480,301058098604442265301817778,305893211515041625350085043,10385831735697826784412456428411317,309522645683363088961083830,5174301065441922004403806398920305781714229687,170161387157184810844229622547298392506,309522645683385090199984572,85080896392775852466333774888106891712,18599736241046093388669523465835583956941969861,2505873561363520493802665286086,2317700629729882789376825760199,6896603640647778808313998771919306,2505873561068372577628196182476,20771653705709708188244237939382734,2466254644403037800099063536079,301056475002731203686308305,71783180135056067456534819369097533907,1339493639824172352440653328730630655318484,696981374102783342633197795423546388781525,162185370066125327062785783724791568857,5675490060570356455681280299529116030763986305937582959548801097832925,47818749874776148332128521339299816302576155955543067919766320952491547135]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 432033264493806551222684679172828227582788844310329148337209618261754501287136271898309741786406781033658508910449218667715084805532361158894554955912580249033307719888362203807283903368601382056283921065653603391130724044386983511049510692384692000051114839244396247389669501132136467526925054176342728748009171193323169824344753410919905099943550621940349320909735925712799607701621115830346033412711814025242341939505058817200342617863405137582920578483447431099087670670629628535496914598967128656968825316082456285549149931814197787528996064799913626914888764146052631594789045816156159668376673926441232864223051950975964523209754024476676072035329548608065592499677411938988066293323155242410478183502634843450366854383875615904515058344827583483905750547393713080138484982192155470135069180606267142830678274044076320336589158682354746112349331684223919891613542059599853480563106903416274800876970203291674208383423766365446618257405623491308667125072991387917022156575100299264256742426256932073595188260088883152786095717126013412847487534714991571936167948573660061600230253353747200747821399448052616153410723969600635688736981593252013890801107990491273134782633362295023612088428746675597399820145154863108206407920366856413431652106102701495413845734776052787485552563425461686976662943277991806579975139790617387870721173835339933151295497846120488220149609620326345025838216530388283905492245634948914019320096370125101894535454931414892434504072349805346993917585033626619014108302920336756267231748273887189618692845377600543430145291110714389904843130553540208938729877653590145316227792510122027830416136203453903802942083589045575143089455031650061043149685983786693897120761630080685818743128976754657879338931006182147071609771266002455771168238188668172484730814532199727527830610695285077881449829580199855397207345313794566446201761346535675469787865963771909564774435624728835358277389505422279085475089238768615351395142151662135074267902683526824873801243466335643214449577516159256977913428867497181804160887094397142979402864585418810603866789985249448659083661132528337959574463348198933519711279466860268664446220208095489016734365355442206442017042581149579243927080451132092673044836348006444673886307884263005615812354290285995348229257271801667841559578919102270244663971396580451719269652516601436171641517382555509451198463017520530311278130670331969639904720299977120546573638184013279485140420756565605276689966137423644699519364232089250302110363936030901543600923263368763977915243593444237939976814926111106837959791230366894669550869523767313130598020186401646304924085696354784686919478454793068688219161755322965190768443877761705785838466051437771851131894114128201115326334338924658423285223722663099934309392215399026586403467025154157668953233718316014676332777008329356503727471349721549934418781117160335529792642661404775192898661091558696197008418235979094931927738543675102414636660915223396241044549701811357269606361912988217214051051553792497778827330464958926466351536423738436322381496149059610784061016412528590721746602889293350119957146071571801525808334481173915746137255759962271956441040285104297838987968393098164895818974156656467688638282498667472384423429170663318039748621191213965299163732226761249103872421674076872644361737756444)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51426652239597034164260706968152996739528697426063849008568840,111663427819896780467389772789094816268,301056917940763953852586526,210377887072715337828145697,28558900489821458297999870747515426,421287938689369804277416478490172776746463462557728165161679624740,20528155833606477321803831685945893,301056475002632243613276710,270832296386511996796017194,32470161148235592407601,20771653708128592628968841909901877,2297888751479360593248223664694,20771653687574787299893721257220668,20771653709336484908462598176119361,20771653708127116889442945145772612,297423793991242603572075080,301056475146855187855186505,170161873994417072833907209801005537867,1393924860501682491647559703147972599913047,257525994920620128942168665,27009258270715322571355,30586745259802043801457001245645405,276876482798848541182433886,14318407036684603828876869458523040495712246370,20528284579370858365524940661463655,631625222361430574600788342190643834657384,9655496677275328908412272786709100,309522350517445710927600237,204719610572299531364437101500917488246,170161711576683920953522628248590359162,210377887631161691622087313,37340732067859855055514,28272977318312670259677894017304693084011850496420313162141001991989107368,20771099036028146418829996111436468,304677201370999965267434272,228514431472867653446966051,132938216032259358608152706859912141616,766338757518985062029273139309362637935394092508683058,272039156062703967096019763,214005550966275606895303476,36602538098514862840629,232139880982352813545134902,20771544757311301860260134815800119,233348806928121008575748921,308311357329288577345133370,308311358410152487914052411,308311358338094893876124476,305893211082586094927354686,305893211514931659154922303,281713514026615199983999808,272039155990646373058091842,11419337376150976937044158881420621383797578563,288968249103578128215972676,288968249680038880519396165,288964117032905617276410695,20528096412485771566639798426016584,18256080225828098485423860411013961,299847253152285948957170506,20203696699860567391509100359097163,20771713137704694238597076646894413,20771713100226813112802274044025678,1393966070626132789646864592740314500045647,232138551825778662972857168,2287990063621260711210505214801,20771693301655159348601949779139410,3451289531248149565634668256862780456891021418925285149550276244314963,20771713129249887617045313239653204,305893211316773275550620501,20771693296818570590399098002873174,766340221563206821964687578399090461022318379293481815,1295922874538893641164783074424582957341528,11419359166853046860616916118951880781259348826,20771713137711778058537358756944731,6277859094678139987830289252907363569897418072506999151452,170161873538816450241506054513425128285,170161711735163216163099935720913247070,170161873865676141942352573737083345759,421287135146778903873623711473803049478476936618095898325930253157,20771693327044077426245814973635431,20771713053077672967957051801344879,281713514260802380607265677,1393966072005901163907044857711622704339926,51427804804965523671085306003573661685617709817703948998679520,1328619228024931396194344475423367209688058,1393964742534457083734110066541747548462076,766340949593018761246734227272806494826246765749902335]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 23010372132302359207037289117125302962536908981657881637526674306269069092122253491618179064864149145291021502123009064502147663601757732217913263077029004722984482173482482067653516966284209844859345221964523303545811214901729621591099231967160810090653001343997562625521303423626045793840760252960809165750269961754470893238478764568094558611503706278384424849744008132322963118111834122140111509177880100372241061981013208863407833379520986025320927825804320998189682481963729710889487435626950101444853194851753654797172787342829306770786478957028901773652795589930251418674028204137318814425354558699348559009486661335148703400347025567878954519967079393825509574466197378041000668098726258572195977888204510901764657457810048875511402794885570646967794187191987444096420795791818937335203139715651516565438564557472116281585967364286453228882337687350401408904129532931416868793321348230952843914819370673671530018675757046978983373188012698472394503992816992985060404817000084196507381279994330462253695535763047665128287053882336869701448672368016638258900744822718036269451279600938929531980399441290433011019052030122228642557353165411408039278764946938379018795153693487452223417668917032461825240805173855973665987634220880653978715730726500912850043876049850178913147291392677842399741567275631253399335632773081768121992103195295264279550738796550131768717905034654537819340336666612155908000243265577054026301514613763165276753797953258170820144115767119884047561059990142436129152273823216436861458102381595685036496204957281789047694831338407634524452662845107194046370801896325190058123797962415838718639206368002801188915055787350670471564352188979154171186979750290764004345005057869696542412887442781484212291075996431732396354551694561145510520118025414147664992926768965336036225233929891194034483044420971630450928923395511250162526522583463004419124783276758843144339832032347791250885836170361397312979250044185136191410271952297437212885518321537781027318842297278710520878881693049731068300292175447404599658335200113764282593172720506425602204294899052130272740786908687702694426287917372036130399205610896228416672699162898602081631705243266411730568163227342450268943835520371397190512400916715758425795702735161506763671900831735797765525026332056956172205667796684825809341217534969049416628911250208507867509322484083725442690595133743308092987974769975700755299898046783193640002480290765677460780783863431653570360808186370920217846196843703145273173870502391355743314960367487775427952763218451712225209442576825507773464384020679143769991931144890059413344350666773276048237468942415900458269437329050320309672700740029114268943818673410291709095704709843498905021996720845297771504265613195828454062701270082628598463782173347445437538925395328887346632886560576202268888294832342693448857394112186447180594892052512929045981295042175189151269264529029703036106428352216573352211662122805232083639188072226166645779290003408908247142226230635490515159204385404929727607817437238124000171938348214593149274417900774119646960734388445403327974980588915244757988075502929899658418003007743064394082162793399596850974972658033611102139268769575112709506140020101223650517456827325279857814874422915782915175850942204775155230806501213543635907073850983340299523284702685299293)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1393964742534358035231750112618714414455809,93547479198366548003751736727636142463589326691784,170161711527160275048301463432374525385,1393964742047530683515466000483927205354954,19959772941322317344381643751955915,29856974740725743968921741038099916,307100217774198551819328974,18580935525779334989997342729706962,20771693301656340156395449304227287,2535602256783455137083115707865,9168718792378057743943612610026970,766316834682181990622261911791399916134417841597455836,1125538955943208975302818594167076956758524263377313245,228514431472735712051633631,430395450176852902573907426,170161874024127633776810379594112966116,84415795537790888402028072233670942186,37222684198515558790568457725490535915,691494980519578966802372186125661133741548,10127233428721489976490416576896571751715182606495087664621,421294165574291307864734187240452856049452969125867989300088315384,379976918495171830028493852588362680506479040516489851613283637242496311107071]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 817067013441139773559708452885402811290592034243218545149318905625814067123678149092409506554494396395234507194327229599751036406582627092126785660844288759058300050732246324957830412709638258060907599864589809570155556772829747027841260044859263390905367721180617407314881270417133418018873344544383271234824206630247116407474244702612779297628235168244920627694397389495007893104021077794220139399677076424358763608337669645644665261642525096929775171951392630756366587302285316532486295767658877989428278818108165181741295847194373444541545053772654055551337274791938400676352062481108539876157126529691460223709393649817151810225817182187828255043956021324035670527340370513859866018550661273901722630266668885591101620130562323617356923359146630576701335839076094218279395586122360638018532675533556916739341314424727870704366831506268196390634053170317540954247641660846601748631079898986609224712590581865611173476003449216644091935971887808091762787602376273002882186576799602389759482700745220404157739048244918292054965773139954358491797686493474140086018626372863099713539864737916808560782099606110973256121789753865710630711880536288797904307943275453458024141755057335707203230528558332110470008394391228575438198502531892180670519613978456593048311462537127007544675238204842782003075678030700160380874886497558376450404957023702549790131121717227857174765052052269761448515562790117039696390696551742062543153911288684680831574040350153895460693955937097188131176407473306730443841116642616663182386043131153399825358803436664273023747389202526567392886603789097063863307107881056285576718485238491151196275304148142663505940920396089400313523227759841503185784918192820781211531530246120537876909014720687345072936316289997128467309375221023845061650648242659367732115990819888880460164510945703537560434049970692896061291650051656950357565486455921178960147753112354507334924236035973251430421114827677554028880186508971580431592272614111290922632037937445118956758393941690106710986726735391429263344880539378520442563803532858282532330806375122835559794849800793784767118888725870270031077760044696840911028196311790965355512978894689170181413484889049855134366737962959774336707670727414780163540587228606380556672437191485117931319108230205963953866878267819408305657363454262917145187598493520127896756401593146441285231519384777952298813409580321330337811115115685584856479373083268445402596397564770803522792223135359342814786672007136191401303421403664908872823515071446208396602540630455531485326834850760606244643348159531332954006275364544474396013348778127718781730309020261187110248539228792256224941492947687712416511940174309738876608742441806617450534415839670422379304241562699548933195290594769934194797633439685620836603923336915310805382915239652054184454876204816909668822500229314839394624289418837391495584532673080715589348158282399164841732071140804093689893620083889919869423699754873504483932773121813882)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51426652239597034164244350151914406721720100452992580557119072,93544535483664793777131581032616760522900878827253,766329622955329446749118118969728134500505539629194998,28272963881132700361132476497594940666775138496273706126374996478526398199,37783490024808343314177,2009138759270672084458079669855341113155332,36454063294047040315142,37340731988683743567624,36750364120730999987977,233350873107572455879483149,288967953919644155602280208,288967953793451003301076756,20771663611646397740450655239413526,20771663611648759500152842365443863,20771663611648758923692090062020376,2268180606174235228270086070042,766316834682181986633603447674534606177319769850421019,93544535483664793290234791022118971363489563385628,766316834682181986633604081504671309122280964016217885,939944325457142066208370247617755514309179849923534622,93544535483664793290234836961300116719399276027679,93544535483664793290234783767383371967611393580834,51426652239597034164244354139841773084563266713844943537446692,6964426054529281154366962495155430588612213108032358227749,3451184211122412780531627266208248780648498808842294300871978627538726,28272101057514805498115094586405405159192665194587067242000019704582381351,6277667509716434834502484636023018487972246914076100173608,51426652239597034164244350150616580102348691055375843444301609,6277667509716434834502484636260717482624875302406828498730,3451184211122412780531627266219138481490794080220270209546065849917227,939944325457142066208370247535547673023583136928145196,51426652239597034164244334198906827430747415906601062345121581,6277667509716434834502484635904144811686818569558212648750,421287135146778903873489645630525877261475371423269186308708146991,3451184211122412780531627533991416399980351958925807059714623165570864,6277667509716434834502481228201836242814539461193368510257,6277667509716434834502484636260671542558142104773986131762,51426652239597034164244344834596765482835598171615179406483251,57052578238703871216574156757311173830993865276656872038375221,91354825628434349714041193250821929459674625875770,20771623972177255674516876769369918,1393964741236174875829218313445513050201919,20771693246038077581674770077065042,51426652239597034164244354140247956073988007042031721173131091,232141652194069435005706068,421287135146778903873489754561429370559342609385190407128518270808,9219996068164222128425332187893976396073436433151393537882,470665730046104525090485430581491037325231450908615181027976748892,16876985321176862428486895385616223,1328608592983862040797475369833766017310563,20771663593507787809532370331377515,51426652239597034431918650012735897220022127602579219908403053,209394453783643244230213300710244942990952429064666457123757360921869224909332979512385401,51428148068995054188284113955995580774790236427520357585297275,2535607095438789163129284370300,170161711487513546447494855833288974222,1897366487975644346659257797561225970700636710240502461308170564226963539107946404,766329988330738779474847669922372959673771092123492313,28272963877837873812243977656618577806606507564857979925907262038799720438,766340220447870085638151224052487375406947355220779000,2104868623004822594746810167880049511363229434188080178430453307011071820970893311]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10992884655988796311773466283075795661023695932937026683291629426259274483528814204518008088421987276796116575065084102925714334166518331457511434224155585968395045389903857649005442793142069295616162671776555221907136401856043616399964646902570913810534303777136813066635639495178159834111776359277359191824548864140409850870407191229176673778931221601094684963440772875232090340213078403436191437766361462457018259172076437624193240475020969339564825908613472719555648988012734983756370643514645080431575119428516601790999297187784098871543362734549741907931480340084054508975949311040788311070769217186913767422635623299139760723093088467906343894636469804638301400092880297789336283955387735901699872879998499124780028108009019730724511712238909785719642448289889870108801917582028741586844898470490968843265977614203454641237596339192703677313822634053882844150475658388158786251149115403235226316101623030951347914775708905656294474207028382675076520726766271630235364257786181055548818782412125691185145934468046360558860318029593845624026915274497091304808728778325775472398041841237461821538471341623793437976186180094818735223061748083918553508704277072444787201226887661264895136551978079227372170620062856443369960813394779825735957165266498013373540222849727712987346617027374145904110344034399944796423481808354783269153288775204356990442479968462021124632474186005996513727569000952673337448803330552425743893746115933150013638186684991004361729780726379803718412624330980920958835642093197505047028040232019474757203130108690073209244730857735966796866976650894462109327088642137427969821935389391902538010432935084489525003662286411741113008984192683324262765326980518045485379801370060929721847378849881796312360442534284870559721882360550808772687931616034964311312437168592588316719912967029584042484588517099498549120658669259450371328509706318200907240651530370345892391965882011477009589086609668348366729072317940070842827074543583966046917611730335156636053679095484711595337185789244136669224669093990704334652607116832385368829371195532386423858198402635618988491906728075235395998146244341131270228940052463817759151512277713763210724779116912419578860770371362470416612660001645114722969092903030575684741432660293862842659642559111305888053770494666173787074963318381920936205387879473741542115570983130647304160264486103549631483064275849241206655583613355654226625098205485639655503480962521804224299491176343197275064880796726104835350402405813437453082140386390546763937036597719333983039858646487070143778319493025213509092958529488420667266197522172368594130053077877407395123232594219061703189840565259731550598334116420792267262037313317776310265193964868392387412649098411999440728356614907978812841305179206989365854914009810710605089736314578291700347381237313789581354576453945949972136814167584810003977372080372716692873691868644788831518477548110553032610321289194378482986067454798519752556828295923039009635917496085345874800374425761150268097659809623782346207816048562491935633505352051351330298609533426506546583843083778884601730449427886139160777934265089789264812629673382814351915314574671263404903599339708122953640)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1393922202045690913352888580670705019822479]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 400 s8 8192 (Replay.Compact.unpack 400 8192 6211891279894683859622766242179989073441427730346434474424293828282749772557399752902483300219791940367467179067633068630518327078394796313223338749169920559958188615563924785130013788371217545501521573012404535845714847363617643915182952995574358292249332829381644556564347377366110675931278987980415225793431726378148089663494595152548102233272092710647757853354076017961998494226779065364736286394034906775949761263725918456946795549955518830181560533345136768132329822372227692702404229179062944166544059744827639938497081606145621718632755133201303644558671132420677651653578204952266664240085139113861974609650646161350907249394846782011640819919756884555533099040488823627887267410793104039160572131637913339177190635575592650819127705133807968368425174805972196124036578844035190234463231852900583499296015038297563332990984942266342538775830194727937462664013631397888348560599557287684895758746895748398505846472146489212599536072342323617974939436221642210599515103453859156146423635460632168314460671110200713027506664706011496154285936780893409339789103766721525691817910181267180735144417503706915643072799680437731715397614675890557183488738094688622021559669700186964708304489224249418284995016832350402252392343779667816714382384078363861504313610012468821914899844775061532004855703678880205373415172492384280772532236051720980564293475893512357090566493834053434675127784844813107522577666037247616961642738934134389814817273986520692349506690816188939198842008309534588148708738415228222868243395387924629566699240998175865490123398602743443495090569016474288099007987679579617018761376589920512137647570169537402462004931120029191971499106057296751945300669663967669441818478599556268654739695115655981007735047480475230451889862093021758849858252255327435926539233305558427239997108749987841267627738122748848673002816314797512154264584905483678622661872761838269912689894174903357431513913642924796107091088473419462929118308866808473302982039729437713163090624774364017754828253505704491317936855052246388676767132862914359262940173650898002075076257042341942249762112092523917389155496767930172385405455716471715682002663074566109)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195424465962778789349955595587822027392080104157419399255425024 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))) 8591
  rw [show get s9 8591 = 115792089237316195424465962778789349955595587822027392080104157419399255425024 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195424465962778789349955595587822027392080104157419399255425024 : Nat).testBit i → i=29 ∨ i=40 ∨ i=45 ∨ i=53 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195424465962778789349955595587822027392080104157419399255425024 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195424465962778789349955595587822027392080104157419399255425024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195424465962778789349955595587822027392080104157419399255425024 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
