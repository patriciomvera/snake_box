import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 20341569134595))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42333143965709) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))) (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582)))) (.fork (.fork (.fork (leaf 1187857) (leaf 44531361898505)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 114908697059469) (leaf 88520417992841)) (.fork (leaf 114908697059465) (leaf 114910844690577))))) (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 1204243)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46731190509587))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)))) (.fork (.fork (.fork (leaf 1237015) (leaf 47830836387863)) (.fork (leaf 87421443301523) (leaf 100615582834835))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118209782145171)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (leaf 88520954929289)))) (.fork (.fork (.fork (leaf 119307817394327) (leaf 101715094462601)) (.fork (leaf 119309428007063) (leaf 119309428007061))) (.fork (.fork (leaf 119307817394313) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 17044376608787) (leaf 50029859676187)) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)))) (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 34636831121435))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52229017165847) (leaf 52231030448159)) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 52231030431767) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 122608365592727)))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 53328528793629) (leaf 18144022437905))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 53328528744465) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 21442960056323) (leaf 28040029822979))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124805778268291)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627))) (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 95119098552483) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 99517413531813))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 56628003282983))) (.fork (.fork (leaf 88859811120685952419553286) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707747) (.fork (leaf 127004935774371) (leaf 100617059377319)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 97318121824393) (leaf 128105521160359))))) (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 90067113590792198824411146)))) (.fork (.fork (.fork (leaf 90068884532267570048622602) (leaf 90068884532266470469812234)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129205167055019)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 103915728511147) (leaf 103915460059301))) (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 103915728511117) (leaf 130304812916909)))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 130304812884109)) (.fork (leaf 8707655931444491223180) (leaf 1433647))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 97318524510375)) (.fork (leaf 131403519221927) (leaf 131403384971431))))) (.fork (.fork (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 62125695688721) (leaf 91882494649641645491191848))) (.fork (.fork (leaf 91882494649641645491191824) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (leaf 1466419)))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945699) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))))) (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 31339638579221))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447589) (leaf 134702859493557))) (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 9002839869819446395028) (.fork (leaf 1499191) (leaf 101717107859607)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135802102669479) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))) (.fork (.fork (.fork (leaf 1515577) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 66524279021593) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (leaf 103916399583387)))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 68723570860085) (leaf 68723570810909))) (.fork (.fork (leaf 103916399665325) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (.fork (leaf 69823216672799) (leaf 69823216607263)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96111964126363120197550110) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479)))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (leaf 55531042021381))))) (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 48933703852103)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921869) (leaf 51132458688581)))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 121509793849541))))) (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8265082710607389065360) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 48933972369429)) (.fork (leaf 51133264076869) (leaf 48933972254741))) (.fork (.fork (leaf 51132995510293) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 119311307530437) (leaf 134704738771141))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 65426915254343))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))) (.fork (.fork (leaf 103972048106303450790821912) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 104576584825608357357961242))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755)))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 123709890928845))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 123709890961617) (leaf 123709890896033))) (.fork (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606166782115))))) (.fork (.fork (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 57731139264581))) (.fork (.fork (leaf 59930430971973) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 128108474425541) (leaf 130307497681093)) (.fork (leaf 125909316706469) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 61029808365639) (leaf 108203214782563847118798886)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738633)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904))))) (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 61030211084363) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (leaf 62129722662989))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))) (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 69826572574827))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324327) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (leaf 140203907735787)))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913489) (leaf 70926084202545)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192074417))) (.fork (.fork (leaf 132507057660081) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))))) (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))))) (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 66528440164409) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905775325369))) (.fork (.fork (leaf 136905641238745) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 70926889492573) (leaf 114852675792889672658419804))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3293443))))) (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3326217)))) (.fork (.fork (.fork (leaf 3326221) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3490067))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3244315)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359011))) (.fork (.fork (leaf 3178789) (leaf 3195173)) (.fork (leaf 3227943) (leaf 3309863)))) (.fork (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3457321) (leaf 3309867))) (.fork (.fork (leaf 3326251) (leaf 3457327)) (.fork (leaf 3326257) (leaf 3375413))))) (.fork (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3244351)) (.fork (leaf 3309887) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3457357)))) (.fork (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (leaf 3342673))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))))) (.fork (.fork (.fork (.fork (leaf 3178841) (leaf 3211609)) (.fork (leaf 3277145) (leaf 3359067))) (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3408225)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3408231)) (.fork (leaf 3178857) (leaf 3309929))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457387) (leaf 3178861)) (.fork (leaf 3195245) (leaf 3309933))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3359091))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 67)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 10201653272) (leaf 11275395112))) (.fork (.fork (leaf 11678048302) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 15033171975)))) (.fork (.fork (.fork (leaf 16644104312) (leaf 17046757502)) (.fork (leaf 10201686040) (leaf 11275427880))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (.fork (leaf 1138767) (leaf 15301959780)) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (.fork (leaf 17046790270) (leaf 105562780467216)) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 116558433779736) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 139648178307096) (.fork (leaf 105563719991326) (leaf 98967321215016)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105564391079976) (leaf 13892911144)) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 105564659515436) (leaf 105564793733166)))) (.fork (.fork (.fork (leaf 105565196386356) (leaf 125356405981236)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))))) (.fork (.fork (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 15033172047) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 3, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 6, 30] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 24, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 5] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 0 [22, 21, 31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [27, 18, 58] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [43, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [58, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 7 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 16 0 (by decide))⟩⟩,⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 23 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.bitC 30 4 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 39 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 50 1 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,81366276542475,81367350284300,151736094461965,151742536912910,310099059052559,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,59379802542106,332092513292315,340888606314524,464033908625437,340889143185438,464034445496351,393666775060512,464035519238177,85771840229410,112160119296035,367281180872740,376077273894949,376077810765862,499223113076775,499224186818600,27651248169,57720213547,62015180844,62015639597,57718050862,62013018159,195732667797553,230917039886386,195734815412275,178140479787060,230921334984757,195732665831478,230917037920311,459649822396472,477242008440889,512426380529722,442056560644155,477244156055612,512428528144445,459649820430398,512430675628095,477242006474816,512426378563649,24430153794,28725121091,398961164933269543421546565,58794086470,63089053767,55033827400,63089512521,63086891082,34536232497912903700556,178141553659981,204529834561614,239714206650447,169343313154128,239718501879889,459650896138322,486040249208915,521224621297748,486039175204949,521223547293782,450852653797463,521227842523224,486039173369945,21745864795,25503961181,29798928479,32174977212080062009440,208931102888033,261707661021282,490440443531363,477245765029988,490439906529381,472846644777062,543218612277351,490439904563304,543216462696553,208932176760938,490441517404267,486042931925100,490440980271213,490440978436206,481642737930351,34536448719079703908464,244119770468465,244119233466482,512434434576499,525629111111796,543221297156213,512434432610422,525628574109815,543222907768952,525628572143737,244120844341370,244120305373307,525630184984700,521231599505533,525629647851646,525629646016639,516831405510784,31947657345,33021399170,31410196611,31409672324,33021464710,31947067527,31946543240,31945494665,33020809354,33020285067,33019236492,26577834125,26576785550,22281818255,3664450022650534889795930886288,66311590033,67385331858,65774129299,65773605012,65772556437,67385397398,66311000215,66310475928,66309427353,67384742042,67384217755,67383169180,60941766813,60940718238,302267762492004626020765855,274910391472288,266113224183969,266113223659682,266113222611107,274909317206180,274909316681893,274909315633318,257312835670183,257312834621608,257308539654313,547622564827306,547622564303019,547622563254444,538822176313517,538822175264942,538817880297647,279308438048944,266113761120433,266113760596146,279307900653747,279307900129460,560817778692277,547623101763766,547623101239479,547623100190904,560817241297081,560817240772794,560817239724219,543220758712508,543216463745213,279309511921854,274910928015551,274910927491264,279308974002370,560818315169987,560818314645700,560818313597125,552017925607622,552013630640327,30507002302834934255472677865918666,3723878398533908715133967536332,35421856273850892062929,290175846307156131593326803,2416744296976998188237481873621,295012731564574974149791959,33588581533914097254983533853282524,311907879299243541086212318,23909610725211147210975,2416152801,10469216482,36780085476,38390698214,40538181864,44833149162,3490025708,7248122094,11543089392,37853958386,38390829300,41612054774,45907022072,116561923903738,116561923379451,402469848453372,398071264547069,411266478346494,402469311058175,402469310533888,411265404080385,411265403556098,391706724319651455163306243,31289353326164871090436,33650536567599693697285,394124871286943072905269510,33945864629959086248199,191337842970888,200133935993097,186939257491722,472847183614219,481643276636428,468448598135053,472846644646158,481642737668367,226526510551312,235322603573521,222127925072146,508035851194643,516831944216852,503637265715477,508035312226582,516831405248791,101210296601,2079965361398734984301899256091,111947714844,110876397853,3733767402735228284338795843870,295012141304800008190693663,461828554846755158853521697,473913975381508598435877154,2476177510334555939557612818723,494455678061052546466844965,295012731600610359648588071,2060145022143449308805405741352,2139382855178826834701491671337,113021456682,116241895723,301056917940763964056211757,24989077512599129068293972283920686,2416744296976998214624686018864,2416735832577565334771339530547,291385511383846930658562357,20771653705709708026163038458679608,295010370147117758516138298,85080409585223917500413821525277937979,278084965896596592349352253,291386101679666085457367359,30830500685095895032031022117589314,102286266691,113023684932,2436495720376259463441191375173,297423793991242605182685510,2436538037502888989452999004487,308311653576219430940381513,28042366043830084112715,229723062631056051436032332,301057360662582140735721808,478750269027835068952154449,102285480275,3819501137640591701,3773396000105323967912179667286,301050571450086497807700312,308304126367774272855937369,2198811231504886504404969623898,113022505307,102285087068,2535609513438380717716632736093,37783417958417406103903,3783299521305122794240196153696,170161387127468202615645079795671437670,470287788290532664729211240,470277161668759962972721514,67797605706495997883648211980384342382,309522645683378482124132719,309522645683402684265075056,27009186215327559356785,105505788274,3723877189608053071708579172724,309521760077484981921517942,170161387157184808187556202357419348348,3793203041324257920264383107454,461828407236833154376339839,3763492480381354750471275680130,309522645521242297663721863,10304702164991478401066422056653192,111948763529,94768894346,28883300220580992939598538756723084,301056475002715806500065678,309522645683343297752043919,10304702166201142054406405964435859,20771653702081897369456455469699483,301058541308290038167736732,37783526058004213338527,102286004641,111950074274,4129922732009881355041239863715,102284038564,3525797111177821447951515521447,37634727005355653271976,114095002025,2228539926482603772240298643882,295012731672674566863458731,3723878399419406515654096589228,10385831768338971542009828030419374,1881880445346907620353327534511,101211345329,2079960525695456527984223687090,2109671086638305654581802668467,302259054529800367040696758,2535609513438380752900200042936,34536232493505190302138,297430878405763610013012411,3050428136091370625695795515836,2535592586705838537843216519613,309522645665335495506235841,2535609513438380695724521132483,2436495720376259463441191571908,2466273982050450724810612576709,36749283289814641971656,309522645611292299977789898,308303240906033336071000523,37634654943360616010189,114094805454,101209903567,2535609513438380711117683921360,309522645683349892941976017,3763492480381408740881655828948,302266581756288516842918357,309522645611314291016176086,3525793483219698919142050632151,36602664210315653419481,2357267558304590876233798455770,308312391481982579375968731,301058836456188620449812957,24989077542822864908519858592584158,70456386216624323759461067773664432610,309521760131547963826409955,372358007887384040822149605,115170382310,2436495720376259463445487063527,297423351269384840449135081,461828554846790351815905771,3367340786149004507199608328684,3050356800613450062417428124141,30992789678531565876414272769593838,30830520495764186554687255288386032,1938453072505124126963317885601132298506738,30506011840789780536677421177147892,285332469561573081955340789,479948568225676996370371063,301058541254246842370396666,297423793991242607867564540,479958604479581744309408254,88862855679]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 55834443049700497822210287557670498488868250059356580119425604616265738681744864526860003386890599244562041677948544078266946061714951191369303248622996851053836327010873538205779061257183317241248834070403271803873094118236988449644157814926364860449407597163059465570107047269236642528781985046453205482074687517897279476604831054891540070512648830943384925517748291913439653386397981302834857910590285554266831533353639245757824186635268986982504719373826376512745613413174754730448592813395457080543856126152998964199604740075949634649837759411542901768378307515503528407533680623691882263091717559504678106524770662719651034682336525426388405002455550436760008776703937978092268703424118938558311937189747246922691954886522192294839093853296663785224699932349450202757804824185684226452517829518671316367892043486636490183742742989840622298064250989501908628367099695124580090132538955812137395948285145345092111333908181398950329652509631516171088747480277376480016868359403949564585374825528408523880317328544241676742241752131010042579704082497596968729202645859701764890358543480039008325332839477769129636269727931425944477017329577917470812731659235044410555266024689346043152899004186979747196477594223289537672980762513223749809578161168660617988845899062339520430199547583812350134401296144489187595396361229304773112950150134258862467339600363168793524994691659137001969809477503826999946164782256890361483704037387756848106859683667312878854728534950815601066731878740192481944713444658084476124067296407202077156913550340501211463235307798457200510836155885330990429032266342004271464715901225689563602840242818740362639923495670820418012432364334134162387517731552293959030627813698085284934978381262833584065607060875700580851624734945564004576518876194180010725492079675566529971195333448940214391279319257440710806196724982867859312725594691731402327680139853892048678472274183465392774695011828888143387307368918662882977814616295893631074256840730062842970139126963229647238898408842834502081510444029247998850416711636985843055949351210449972628173360253980202193361193130896290178939398067493280175288872731482414637152287495396464142271515760999508208925445957982662896981432222495369723599794036803016260597172726058788386844172870272801750589262192564595883094327664404170436295712953356231335215086788766148416559164170334993760722461709751171656500964549350893196161284960917867651806436423663575253278432329672645868724480522728367710561045354129645975710303286061322728613749736578285476296722849601014635399841236448724138506839691980816227971912457449880058320002880226355383506305617229533996995770909029704831079267397324430584946920606924554997385054222087703267188514155313421405648542984884489450719702724070185799552182631069884420670325821490017879913739819546655226578698154138850234195383685194711808380306684832858148329920411972490529476266023024318206158718090700177444733212253698030634301936816202708926332765195475181702276411283626669196303484725995127516836397591275636238910847431115228391425799284247931516998703969333307200099335357773979358557298197766688341882215628495240096801352196131031899524504865625989665582224906413605632606211258871012262579405416805944703852866111286477937457844053171171718873907648725244386982460604588309084720411023216379066185616456736746879226963175477570793958813828319954421201774835132735518833593376276274417168081243163005042622713800444229314309085387732404275699211963469915292847655719514132270314608800627672432487801112247503690903352884460679112972432480946894503970593324226440569074782633646089099168186326202636409067428950090854980338251045323678686894504069123038505367091555092234129701452260008105414323066102622583698340351125754419142224648028899122227872110786422102629922329313419248333096046085711644079911590449381070648043454308145914581255409080974724150426174652992234809472253419213714865112504877470156440215896896775157688716838651872430409282325094924955724894600401601521404860227988017991744469424144186326328120487984337908372002665478684798323713927077026452754587953594004832960549954829804799639790127233945797549836628448169241983154189720990561485076042900354376444624532514110292938097361375877829537144322171900138583287970476636520972228212796451743309831605179080330659647609337467715325335519725042322516327319083439695593474)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [70457359891139638563532955323616924161,115168023042,116242682371,3773381483992360453135567294980,1938453072505124126963317885607733932200453,10304662541229516724192954207572494,22716853402797709424417319644860946,3783299521304960605267365433877,114097164822,4209150892753042071183292895767,29856974740725743986936139279012377,115168154138,1257898213499594034883698889252,27585315141253940271372237661835814,3723878398533908723922275439145,3723878398533908688737902826028,3763491271455589137245717565998,459410555597551108461859376,22717170333583424735482398665904689,3763492480676610742045980365362,28558900509164714133691705498047028,102283252277,3773352469772257303686535320118,2436495720376259463445486866999,115169989176,3773381488715303467134850044474,696981374102783336583550534367036677165627,3367345621852282965716307153471,301050571432061101766021697,2436488466673677724694029636162,3763492480381408725488492253764,1393946131070648503378417201441924876603973,162184964378319173067663356096038965830,3763492480381408776077034000967,36749337333016075899466,33650104151658132509260,114094019149,113020539470,109799772751,2268127411667032521142139195984,461828554846790343225610833,2416716485041508486718147039826,249922448552422044946299815446302036566,1822468994867658184605565194839,3723878399419406482655862362713,372366714822651027402134107,116241764956,36749283289818937463391,105504739936,163514598081719703039442622885966910051,3819512132756869732,34831632655246777520742,111949288039,3733767407458171298338078069352,285340734711801393967174250,696981372074324490308988527741520248083059,489630011036498777707057782,3723878399124258614864468775545,32470161148251430589051,2228553225847625515833628430973,454574999821002989960434303,3783299521304906568672933286528,696981374102783361978372380764608531010178,114096771718,2436495720376259463439580762759,28337117550869238256265,302267467254038449236808331,295011108088938300936131212,36601258895891119215246,20284846164662158320711406885868177,23909718829193849737875,15578703124155107335238112896848533,23041728536384761322409794609123990,4540129834176254616,32321614270791040504474,297431911243254763545629340,2436488466673677744489534001821,34240472037204135482015,3773395996563116707419159270048,32026394321216353145506,470287197922664710911759012,459410703171527897864082086,3723878398533872701722326569639,10304702164986902995967419068748457,696982703574227489305465605703324193919658,30506011840789780536690616122512043,3773396000105323967916474634924,2466254643221995685269370573485,28558900523671824005096054224491182,2515763782460643948986347033264,2515764992124333326563903804081,2515764992124405384157941732018,2515784337298990773607721865907,2515784337298918632445968388788,2515783127635229254868411617973,2377133843235266664079709704886,278084522940520851268702903,2218658173032152683010557219512,2387030109256474025168583267001,2466258271770738362762127217338,2515764992124405432545580159675,170161387157173928150219507070226404028,2218641246004390540363750707901,2278072040624667082946726859454,1393962083348219515827364241484561250259647,170161387127454901184551946952273564352,2387030107042468368978693591747,2466254643222374073399976661701,3763492480381408751883483222727,30108185147923100734152,32173968282603196322505,33945143970446965805770,34535439789602838221515,29517817271173190390476,31583672463447323906765,29517529023204852634318,29517817253581004346063,30107896891158669955792,36750039967126250623697,360275538129065881879253714,360268454363168795297649363,340930363831959589640278740,442483380261475680100225749,360275538129070280194495190,319167042423477278177628887,355439244482743809678217944,355439244482743809409618649,423138205676134613663027930,285340291935918021595534043,253902021312832249476518620,406215605402765844656952029,406213243949297436000260830,324003336069786156507730655,297422908529495076428681952,279289906697023172663087841,1257898213499540007081870234338,1257898213499503969488221246179,1267801729533547841065361478372,3723878398533908715125376586469,3763491271455481050856539722470,3723878398533908730530352501479,30911660032861337989466484223644392,35049271596843900279592537636475625,696981374102595161235098419262847787504362,493256788495342665231176427,493257378863210619048628972,4120007120223468589941995541229,4090272371908672979719595070191,4090301392622498481251604566769,4209126711137056274081923863285,4209143638755366494641562391287,4248709354123799555275068379897,113023030010,105507099387,475112864947218479671546621,475123491568991181428036351,106578547456,484794307758040261008233218,484794898125908214825685764,489619974782594029768020742,489630601404366731524510472,109799379721,109798789898,109798920971,109799904012,109800100621,282920816586847326348251918,282920816586847324200768271,282920816586847320442671888,282920816586847328495735569,282920816586847322590155538,282920816586847323127026451,282920816586847330643219220,282920816586847301918757653,282920816586847305947157270,2317687329479453339226283119383,2317699420803901034147696612120,2515777080644479565913584046873,2317687329479453352420422849306,2456355958758781312716815471387,2495970040015913481514661188380,34536232493511633539869,2317687329479453290847770776350,30255578934535570723615,34682797512225863111456,28337333750042583896867,28337045488880106607398,36602663928806581244712,20284796639806441709977091107197740,454574852247070182097589038,295012731618629172310709040,19797969280834683930549271726265137,18661797771563159662425473600721714,24795342688717003559736,166173459780896683451945461498086232889,291385954105665107338072890,295012731618624756815860539,2416750342639167902335458448188,285340734711818994744169277,3819512132756706111,2416735833167861145145346495296,2525695107773648276458404778821,3733781919733761615448401384262,2387034944959824541287104648008,2317670402747001198388252250953,308312981777792936201655114,34240327906621554660172,2436538038388332704989446869837,295011698492852656843920207,302267467019816075650634577,2416735833167915194939288752978,27156778182317086839636,308313128739189992433128278,308312391481982578569745239,3724005336778040008708385936216,295012141268764605508916057,2436525944407211570107343934298,2416739461273719729718365950811,11151717557364347468139342801340338598374806365,2436488466673677744489534296926,2466254644403037751711425893216,282914765478284221047968609,411048357058066173695497059,160190797717480926928280161294508757863,19797929666752836502499743209001834,277154422952952319775224271699651990382,2535592586705838537851002164079,20771544704115466870209505277252498,67134046473138351511050577483606922132,82961168328381060406225802022406666109332215435674762870920088,91546620825,3367337156862788462685952021410,279811905220486822755186768686405522347,766339856098561841336637262116503118820130502510285742,696978715322273223973710376501422668944304,3763492480676610673863373525937,102285611954,252693833344944176986330035,309522645467100146088776647,24015403004543045831202720606360530,2238416850724273468736130880470,421296978304365010280812670081342353855577223035585268548155380720,277153449228916991009379161167478526962,16770857370669050256152377948602193532389823477,3114405127674331008089093152964470326534438631887736083446,2387020430027524740010880537591,508966625503837137563948025,5575779819214125518113684805828328997649585150,10304702164988674459872449950356479]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 665410611593722166830649325554793876682400498675460700816815792550502055604472774256834656457550645797715411828955185178135738863106536039409300486654954593002943281598523779564168172276612145408113080816196615854012389691163651733624235097041308072956464928995234173911940875087800417285777372337398796597433227425481726552331737527337771997792942296771725804646123381259160827409749266105475551417925192558291778596006432880767389453061987462601746992288852665912495603062979375119347948759095422878690968789755516611362367756360247990875398409249621987683842808811555830892630518016929980558877923730710672683729432375361491499091331997206302690159347438748392775802033359578198584619072164546467446032382254705746187380207718686697772214862938186474333366971387345498583485069322692097630315932455933092920340415828079101052684121736254332493412247807200464173675520707728678209495471499715471433335957029011247357217655534543275422737104503656482169092774618818734197357607932189522689644488581799839755810183262162502073940534508243699138034899847168352580674505130113698380570219343172107867636181842713596803716864362213505760521276458044709512540935321461867468210425472309847750947086673517358886766913715443105557407423135827746628300107847283689931012665895865288187190269588908251626821564128564416172272212448383181041980013855278860798457042337618469865919810028209173773342420779016252444698149505338193019877211804399201796764738816807447677287942564218743294644960162631908220351955214937123003326947789100119153601956787124459420320762158725663377363866390139593153793906873180241889077614663477096597836359335829684260121497857696746080831307546987290424160114359670530416823926330133618783427968200572803299563770524789096323359873244356226813439151339436144491991431762424459823750326349810349787567345445263495797364328298857177772234686526547222973599163204257949558449979838011038226647586083903877829359366231909987232023407948511168093588762266131998616977192366532957490714606983692276048703184075429085863289139668625841892945529296068631272163446751239030570844560491418714817072667151472437000237011325544845926541512987724811645176387096066048975078559181139792216353738403814123405142124740458976193281059031105135553513012005535274176276840795969879333733268779783077414608596733162355122169103286612599509149323855114352000431757640066643327258873328552628906862578521961413361941554430910550019698336141216759411101889625455629396837562125045802613833826465844729446227543829368955648776824666376919315347393700425549200811344541702969102532046749130161522594460599140256130747677113561430875726431101857934376153476549370453243163632550567620928078203494633412579584561059820292750995448169486419988477278316748589274217649006062990305657776265105028316393258252932550686798905415246226963565599283440194963846429753261856645147211943937397575955860216651109650261318126482079821582251176598062548952482963270274483468627408964782236242689264465094711410164334689053777282791384142311565780147323853322057756822178981383699473890858459132646641323606860331557411010130517122298231247960095424385211933997643325768482821045436853961546293582027708954520152084048964684064795915633564171695367377595779376780549550016673499914620855824794105240735525782555793202385953069600956318350128413582918554075345765585199700664185254073007800767658846711858117673201310003963401011612393708626043644349450056539401962855521499572849002133658320442724639227263955232756081113951879550562660146722268113000194850233254315502247710298125952704289504316193392011071414707935330434350847670046667884700425200951304511335324850280388276013043053671180798028765352990668567601091272428157141842146123395909957584958250219309061256405950179063910854595131543839692450593547051335043374416697504862321226089878245017436394818158706462199815225621)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10304702164988673919436088834692096,1248192556024252897750059400435963356154521565572305939,460609592719251970575701012,4159633292952730481638818845730,244588337076039802588686110220977738787,2436545287220307378776486646820,279289906678997778231399462,279289906678997778227237927,2218658173474874540779586458664,28337567983399742739499,163513705180270131314024230653755331628,549962108708018707482251286044621739856941,17769470778161000238398614088029231,32173968282603196486704,3060299007143878265346250642482,61149356139072222536005628373580256307,24795162489736195118132,34535493832798366831669,36306615475246240863287,82955768888,95841588281,3060328028448395935792596390970,2387020434898041664810073986107,37783526057994817868861,2047343430893508856518516177117276456227902,1328619228187190663352003563882924587619410,3050424501049698372588841571415,41966770107368231200014588402115310596981652214605412372314110486166836331,2268127411667122595333709861996,22717170333585195676965467746669677,470287197976725500236960880,4040787420632753455921579234483,309522645611320897482626231,3733781917667456045622029194424,93546855044315596242569093614090046616206785385687,231612009524452278634761784168601778303009857568533004491278423143316022269235,2069121502376488532258625379062502541661495,2307797108824925572868450817338,4107742508908418363,2436553755900015493231129433404,18662045389796671580519756151657791,1822468997229237788991648175424,3451264850890285955358113297411006750012332055232282919399110362535256,2535609513438380746313332135270,2228552016921805903403476981096,85080896432399607344587011642351162730,86969696012434564531446507922607955230032849278318,2218658173031756291474678879599,45677323562231731524274072920384882694458347558256,1393956766192807800893858451092503752316274,17363723556929452935472018985325939,766335836523033389012521304099679276272193214338831737,51427927431549018890657109955366989103662690858559931439650171,2238416850724183394544560215420,37045314008291889780094,127329198869914063950229105427293672686673488322029416341767591333429730307201086807512502,2357267558304572857436169508280,3451292824869593006640192917550640007939261584187496530731770564318670,156867727846910454503139608633998448079,411066803874197477285041616,28337495925805704811986,154873317807065322627578498164934186455,85142685340970163743403312975521585744421324854746,90256290609585971590235045181714512239949791630814,70160420072500516816222216952765174314304906696165,10527149669216375941758614580181332607895606764,754362849734614727481116305057431429580601510630266351,51428197150766036692113970522313271571017597941198988159981049,173708786348157133762146228397630740075918317623126275391246662022099540874751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2389453771814943131436981804944410789887968379841561963282356298634161137234831328394739925848393909499008241228044502488390450762724672544445693286945247379954340972563217898140205447557056246536238587500283528931537370025165305545227377973959722495143183260307213494119140693484037564069702232360112899665482695069105981693275498701119138617984704542487035005896323360251936157219423318185530742258201627119230269244821267798894609801104310479870848567287131688542962232778131044262420258017223662268557253032995065254421532081855144860661230391314691237354811021937158442832100036110099479854380586858847615297505717638405427091685088739398001182342689871753910397673866502930133784631856349183453779580260077461907315541144097135676336215155908758530693112231411693455918369761541207710353144599107871366238489823457024157881589573012889471338072700150841650670448974286648984630444106328557933951606364677468998099875441187032955039256314671938902766634855315442000500571520247921508478854543378030383481887400065945210596465031687712660581035171536723981922075020728981357601702916072467281427442597586596807546276351543166408092957048133788430039470449453608518323616779066840579263564127781884355221418027726341669030021814521403489400135169079019026926529360908340389954153551328627204969278566499111441182966936006941036391188488040293274513616555337573131478366668392362606674103188523405361980556154244229680244552063164245852342087537791057688969520460561088447352934320682419188485052606249711658731100146432514719906195078605875143945522606107467125129361673233842784165985193002328928332639363722557102126042713460754230965978888320492557564712510077465600125018677145401850208997370389295632569880657690187243657519895605611097514538958306378820149056626031266440328407870470305075281854077678045617142162070315229267272141986512553544663958239725471004561064348669118163568733896049230135875750003106805468944719848551128643842374621780090656564888259119388661329014308258871091886884362685613483471028606930408555903738648820391299285670309233942481678305114455580270004045139410890032001536999457317270683645611858043104855215676098335088377729207578945503706179257199735178517889816186213367072060946925022115520530822423958028907853515028513307188879261190054341572704650344091888159154146453544113265399165354613857476317761221941111041615922733569739190908736807006504283826825419862602825718004546609896062498869410675159578060481249288664844497709337466947769710636766764751520111166446598106948657554249763402600406916495020379652354329806468888427939125832608293455555974061482693683970295941068023496247579968851968481032817766410882946943310697091977002829953957545099862363293209740270078814114410828830524744783015912720226354635096614942353249674826446280142775282108940836274320619421735499796050907251387769976202154639838497371044826688338023592184228237635436175563395562807415232782394308829414697998326814795308300066260616594951764913454650215899041885226416896961024329555162242535412574548078566170923856709279056879409994585244698500)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [231612009524526332566848777548845757187050032015505671702839608299346035971634,1045471728928394873485707913983759858275895,766334738344870021284217376990452303515743118007703097,10750227907909369841750079104959544212395660864,15543137330317208885504164944141691945188910039967530119524483616144323766912805672566,380176407186797085380599830530711914345794020755838600,1295922874295583952868499104324230856021645,291386101481450518387627705,5910012268173248031760362835018464886768010624661228361429,2297896001934901052658784933590,3451264842051023177438633571240795603584346650823489180359959734359783,256320609110236663533704936,28272761586081981894139120872708806885219125628109344088630648573368604400,295012731672674566862411529,231612009524524687263158711875177386660612737505829177310819872393190167189310,3451287888355945538993418709653907145406131672163858277021521414166357,1043087759789099634360628453573522405534764091800022707645754720246320070198128524437077530475,1897365582024690510766224149429688426955325401415697909690946993470264039481186257,1043087759789181151086825827008567822761546916082933729057649227310485414891835473430617954267,1749126376293324692725654569168866455548422775401365470612776791737883493053470693,1043080796474543580177682463531822526148420197210302699511590288791799537561570938333170735103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 31604803107517568185937607165412000180913393426317381705493804869670520134977188432937203527194415271736646687845505877230684074692252770382460582649057208200294951093139047578433193077478658926210733027953258200157559115219272001200675040944060228215864024612650689604583870228366576519219044180120990303065220269375162887933596803094653914857269460298688449606918063321089213137885866919096650817190656036335124150924133253046275164073030000137980714981398098637641243962567421099610641061581302536791938092110737439147848544829142899450951799052117652382584807976884118266546936004160999394428188380371184613232715984665200601946672653226272030486147981856362793898241569826878832864153590436332943537896918870917612315321366033399420362079314910270320109130643442426010201544820381157216817845590921887387803160906007552265013834125646344351154477476422175655459164972655548787621542867616695558397034836819847296429574499365730431870597139693576930339685973506097471041256777764089572210920738527253118582305785175394437379733288289246558899134923041368172370351527441222877346748067781662353599261957826482880352667102752358245333509611825342564727478009732438503051301764799214628702106004505216112067924187097671502626680583568335472234280438304284711496420708171338932817608964547635969294343280150230984444063929489919385311628448935779071678876841517532645593509344421879273049719351464105553564395343553069511077130025216957663068097239472263267241908121601575842637970314892490983982549561363134236320546188653781066915174695308943520311761850030653526543437749350027945108927578617548988220633383628323375805145500826011614457995775007900313742080032579801309039828411292448201533898634519107112715265047458134079377378290743638919476851743144122493106511630476973654647370181982434228315757499127958311138695857019074187397661749447074000794209609475603485250809492848595721725460285369755497109824242820281192419091697654862152701364118845816551170416519616457687111101595762312511138023325473209033242762986827312618641151028688343200180016059389886081098822394584183155494488316179407209450609336308386670958523946848335859075094823918741892303152993213884930385803096664307063482763086497386667229372463861006360048499209991932348236809649934802873721511784915819272663735106695410400165135713444545475868099793269437020342143310047648938530053312348041309070811940781478519372693156686549981111816958546679394823253447534143847459801917565014844085880987620376264168302598822437867917506778567330238452465766119666506835317691613153989626584777111306577609370297646481400184879520053011694897986636415469389092538008973842596126720202064599734640716382707348992743138045913884904346207249468142238300074100285526897249951963360977758742567852959616509081479267152474162408117327963704136450752)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [231612009524452278634761784168601599853492126357667748882220292205157643360363,32911838036754411624556,2436538037945628872629344213101,2337507670653596706381431478383,696981374102783328122250460749541778823304,295010370201160965587343511,231612009524452278634761784168601778303015175778590358788476945504181225953582,696981374102783328121069797064632454519088,2228552016921805888008971622718,1328615238961551985241418645183443440245063,85080409585200949090504828480282990935,231612009524524688870096756134167662202574829847001691824229799996372787566969,380176407186797085380599672055043777483267017900497274,173708455064332487815599409897475867030026016871768782527121834910764890036637,51427927431550480392141973089526334766139894048516629214534050,297428516934256610371115428,4697649646301314934042841397215953171206586624897113729103036987964776991246306841892222897575860752752744959]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1569349792877007480460335457430900982370794558714677921849564300955205500782994138486196371115326755108511542938359684055355489171767635504056183629861197950745517315882276268746972499007583095910464315850740557382315856954011071256682683830092810353825591757066991830324175563570936729621715274675530209142792726598714140414411640331788616287728502056833319164674014666446107154967329723102891632298566429974060497377752816403647160403327467309365966002720307338232331027788161378748350917554202538064362270367351008374513932290485936214860206080659480522200088205497676887733448422217922107310081244765060725249755347565314682532747273425936236442238121034240768337123462060947705003990423810509947427907066002338186430081339839423468134168319479370362819168751135004403121118298627644250384388334084215185994599119102521030026561841897289952146194893340213260092291767157996801393501909348364371347415780424016607575579239093995287459078669285901163671176518567379660864785775508359666118660873338836922386481182296599996449371295642137027874915635069585558217886460258047217756021118198766616833271235314357540007154111713397390045906228616543704758837422871716716701533376354915265099396216681848157506497247853780569365063319585250343753640669591909014023445590615881909320553264529952229019475556199129377304726691440292241599308081699819026311167259502387352227337411183677292135360317348691070910669605760062720724844232974497450702108214851440120467392798733985702900713608778276445231142184145661143906765313383604841089525795911361905335598044417009521797995232040120981546899992617787928859618706539176926178653398317452848882163343218169999680941063652932928403440215114897949435463582183038069840891039331188546212350969962326541396437676461318870490708317018027234366389108275637261937751220543063281225490091883958082056997439911092671834690634679086114593518775988721323815714590224146575978133521988185010687499862829327175133858701250690427123817922306806282981325530530030340796039513617246746646025054003218972733762923901471255832785979436346618382926050496248604980446613675407617189189077770635194290405564017432940031941502458161627193280049656193072334740675806730419468580272262132660659690773442188768439637816213280627804475956564925735452417959191846834500683391784378779775679569027589229031872519057556948707043548015993094489080497462855415845945675389456182553841239180631105869828018256232200163141780306150206139080088769904732604478902943379185290331133973096647883393773021482285557257155115370498720333326855541837950796580774048691664926315170546318530254931786422674212616916417792755932360696135791954171408374883256960991669978759809676966557794900669804313200644771968208716758496171807709666305559022844195516190583286887447139788623554246495330618789913937009519235828452)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [286549217611371284277500428,28272950381402866044282444356518749982115737971762355172635098619271092878,309522645467177110828194448,1388516896887678726222996641882120607734420,299849025210844260129282709,20365995605281247586097345128962713,1350403942564537833399225782042702287706778,276876482852898336196401819,164178806342241250217923298087833442977,85080734133499023252970383310096472743,144902403888464179111295630985744358056,15578742729772703643040896451091115,20446570584895805610716864543857324,1350403944430539332438731522341208832809647,36455018197933184129718,1361285005047542413680355517571448445082295,2476106174708214709577570917048,1285060426603059688528929517060357298854586,696978714185903634628921937929201616296635,298634195694498312483773126,2436495720228595419067758451399,736400263281065555128501386069791999726201117893204692,1339506269842911637459223167849955852294869,35126023839124121131736,3377240671421038765167847545563,297428959638095568348846814,29518339723916216670943,2347399097134422739435815672546,24989077512599129068293971209984739,11240887867063642683024573263847597223783635691,85080409585228759254296400410623384304,295010370201167567220513521,20284578703115077943512258856327943,10527198655919913101539439535556332710306782146,2535609511666376301565629471688,315974441694670795486026787976995204864862806193983219422861368293,28272950381411704277091642536938932272874828952857506726053832786308930546,160191203118091039390348069587505912819,286549217611371255017380852,421299791059075372581886871318867430311639626939884412356263681023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24195916311777054455670677538411104712909518012672927733444935526400117332722826698949243019783757915017311938488245907789097846887649362715783683874559564111655377198878090390543015642715305572727098638459453556633351751797886313002518247755931931113782336238693739680118458319274619175937520300152408698101478083505880430172080767300813009923385187084212396738344015132892069331022961202365585376237794117589053505018778862772263157882591383965665118835306173656910347767986039228981883862013913223537742723867418249731908685452162396073656131375534684644320266357604452685374918351985931352272013137843832074870676821672306256743868990006093756014381131152947424263703215538021872410058857559316811242514859468278792923413843201156853317029282299534751502844396969499626848708321495995096231290972695069022595586316873817659277753057440136867228252396577515489282367054540700506140462830361578909414154148168533768153142658405308964095767748310375675528013811336729159040963827390334329268375417929623106305164763574842079818787161944569225456218544227211913601545838136499547188517070288915380093350574797740790396917387492778765615645666370377901196499769403734410857150811949321946274470145982945170496846794418889467601219434881469819861698949856280870010842274605504442904662281652734315422446078921091376568948457246857905214538905033850001235543339131887553661864035909796843357955308741679373328905520345942602662968312056647281500131221159371477105766980306846174413423626491667780941410059920296143780124189428600346398849433000793122255021256511778501340882029037492843496322495332114502917337515719355323861072268305866859384040605332856542212174998863769367361209925779160207521698653701324611107959467712942143223479910772077277053728853507059390117631720341491977417132876113466136841757863021454546704009461011213495285659761898367276589613392593422190262447339552182741372911388836513039043532410303768468388840223633701695478973201767532830871500827380961497420467735616229567392654793290933707148919950881281448076951800343505880922799784582408269404493147491168824729049204649364873636283493927663287149898776319990533203163283484947175010636383627311210566303227021632431012979622149960240803956817853312966296963750646475620726967981919729309459086209149105450731149179118168806808884158228806628357425531319699182638617671713628499738726528765807269447876873113560643320632667004271488811121880154872624471237173327950783375161234764308998551427248401952011327103776972951700716666448880642938272137627266591490183193914825529982541457967233342922095739547076722387613057055955437614196850826738172913313841123336549206848213732648139245877562924695701862795351844055547818932466557274649123099722974237921792995273984369270777506301947602255301258857267946735869793848309572323906830766660178967610591324352379151113302454216601900207533475347077956911887180650166173675516567319025855496957)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3549179592655150099,1361287663909043520254777381361671472126997,1361289658887129440048280389664088835234841,31879811277092125318171,696981373615926269470915442552304879705119,1285060426603059688532029074533869735124000,421299791058940679494775002546887844534452825363909528030439971873,11151418072988325298710315240017896426721778722,10385811996363685016678019982040100,75439316005,85080734113695610434880810926968806440,85080734133492979066594167933251492910,19230042004891513066336222298774575,34535439789602837732400,2416720116099134423836301368369,285340734711810198651149362,259947093583189105867267124,2297859734160186512993977932853,2436561009897618968197820128311,276876482852898333780483128,3836152894397205858900489783390719197829012537,309518217906306064357268539,30992789678531565876414268742540348,309522645467199112336874558,10348711026563363692348696702363771761456061505,301058541308287839143500867,1361292982525234388692270779564035243088966,229723062631075845329591368,301050571432054504695733321,3892234614885201898028365323342,170161387157184804940532860442506173521,4143813095423581266,461828407020607583086943315,2218658173032098639815028776020,4050661917871631396599383661654,3050424501049698372587767831639,18243686561005654557808087485114705637470837852,24989077562165678022353925388409949,3423140386208717921,10142403264407387126731452154420322,309521759915285021760068708,23041728536384761700718761183353957,3763488853161210035830299434087,257529537037775644066323561,2278081712621519810338830163057,2466267943767591090154230520947,309521759573011450078993524,455773889440793453876878453,261155133526676654541413495,31288920883831541243001,493260478438632557954407547,2535609513438380730910772796540,32617663014660034665597,35273309543754053524606,67798741600669224645452894423341997184,303470489268775985860320386,295012141268764580006501507,3525804365175551058874964515974,34535439789602838322311,36602664199304428952714,232136189759849295519194251,232139437269527187453942924,295009779797257610433043598,24989127097901136677734560738090127,301058836456188616423283856,1328622551581698688971666663038947820575889,295010812923025336249752722,3773352469772257303688146197651,37634781048553328581781,3050435381382074904257051630742,36749337333015270104215,2515764992124333326563098500248,1901671769201714720458137410714,44214974365898902536844484252674918008472383724700,2535609513438380704522493205661,2387032521352044518912463150238,2416735833167915194939288624288,2535609513438380717724418383009,297423351251352848142474402,28272869506508217428979976880314516224665637908090304637876703962001841321,309521760131583148199025836,309520579395827449620634797,3050387024349290319090063023278,2535609513438380717715827432623,2535609512847994848568916417712,20771713134087214659384079620971700,6277865081356719887488644578756705666933600516074448624828,3050387024349290319090063154366,11151712112846314364934975364545932863846325441,37635789863667294772421,3367345621852282959114673986758,36306507388855183973576,1393962083753946968701547770598058430045387,309521760131563365848554700,166173459731331928607828339608989146319,2436557382677474330519436205264,297423794045288006176939218,2476149696628070683185024572628,2535609513438380704521687899349,391706724553847431879597270,238184952586128548187151575,2228552017806835285576793922777,3377203194720630711663431949530,31584627239762734587099,2228552017807249618943145876700,2476144861367676229619079421149,272040631477986096472169697,31288416254140858670306,2466258269556732706572237544676,2436525943521749829172438277349,35049241881443712377145271124761830,2228552016921805903403476589800,1252388663997044768903163283301146961124586,295010370201167567222086891,74445774203715786664649797383481400557,24014927624686742370886763183381743,257528356446190115056557296,85080896432399606901774991719746804980,3723878398533872664338930375926,34805427028982903952681496392342775,67797524626382444011397843746247810297,20609315192253433193377055350201595,232140323704228161607474429,24015373314535170207209913720806655,297422908529501671079779584,2436545286334863663240038784257,27585225986602111447124855753579779,149555675508627120747522684244203805958,205376111180557190199366586613709806863,2525695103493445145635467238672,33832327020619486815331351280917779,308312833285020260097531156,1355847134777367443422545915224913008925973,1260165177169609706096111527340017896493736958324055319,19797899940475415060339222150618396,2060175245436675758910058470687,243021246520722781740604705,308312391481989175639514402,4090301392622498481252409875747,493256493401476282554916132,3783299521305122776650427079974,411053226980487224038825257,279812878904870586479869875017007013167,3723878398533872664346716020017,37192869922289237237043,205375867702510262222590531748359707960,85080734133465167279417053318921100607,3050424500459348492647939054913,20284826335851861729320266833141058,27585225980556892053241351174397251,3882326258719940343936451812677,32616690140372225662279,32174977212080062176584,30698553024673011178826,232141061844209301687639371,290177470341320526220238257,1388511583789115419097755909067700927733176,766340952402945327358042841389676820217934790974676411,1393966071924197105597140924714416485703104,11062509097488693951017125307846814380531064258,304685908342177009932180932,549957454300375629180087241001059392036293,1393966071681135006523692508313782210829778,315254382410359916764430078442704635445418785620377910770219953544398448916546026035231096320632323619262102894321151]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 263348852112186236831539005373477317337565832833895088263854962403817229595867838298358561083511261735409338645201514929099781498942541182527908263949844491326152732842053492124767842715801286175866236532495957159439682799390717287048586177451921880155310321667894871161150893605887619889576787850828872824177928179620223504429062149679519020502199979664493683226561901847379634862854024029695497020815622411811952170210762329922311699935575095223608007569032377587062081528207477545718283314709830530997753238863517953133612466536418796647570616231488501160784177673405834676032887160476161533633939511156311656647549714605068958000916172642227071538268952935974792447996954753380857780369821543822014659415651150463888110188118356002827664496786173134596512018798655611345633771424366143510932098118257291373643324514257619154736057541685901084347973832879234718671620568776280907546955136301616231462727846537169776386299009803671430992073602718792712511533393072320966312243995513774469370352846421016959035623370004822485025044908439189412330309407725246570307058747430198513314940504180299090730629905027146067176281648666217225081828232109896878141966176107217661241739553781530125101772608272601796815978360323453729917920583702822203229331677316180920125164810678685034202749829760805852881525213658411474675085182194155296148222193038142027724740452961722122098681825021059491050935098535904692244988695896240050436193799834246015207045419862012480135584749595473168313569870318636768239272454475475254757915158869833257679040248270072137644889257301102541781889671216042047318179476654196353158231133834796657169246800094452269687515315947374586201311170482120778469746328740198830630812998222477487265071817368408958122938842701352246399775913346848474457747038499793218730545522409979403836208960577783462028802981355942155056988240703466249341198915852328609808857249333710933852679707391696796038422594737690542593249105027859104258895352573237219630960793205808838859383541775420291783547323736770775193836624938087335005746907750618609453690728324399776876528842367872825221993349987018171871351365074445194858548702026643649452636417483845951629182773993439168581415822616853542357523277621061331147144396967144241049795989925865755176769136029475664345232132292067831480056715146258056834522645861326745744033300892366704107066194773903908817802080860219478581916776172684379058266449260984687854850679784626891804318296566372732142542514068228805409952308938214979325882635889752858508574048836201058985407821183591177796897387738995793226069161884189867702073131341408029610204341408677246379477221584671196043749699074666444160886118959914251748387662825031405428269494439603759111351509336216291965683935746303240648476590560158457144727775660672128399008395712412530998301159327760155350539248274900990419011103405353116857472447300465539066259481131466621042479979455821221184775737877602000959399822292415314689302021489932443192233857979539469865996230276014157275880183909088434723725896322526168588521246164138678807048199538780497805270526028033603963663219874339740282394634132583316328234372156713651812907702809706594337792730088394064882855803537189342426479902368408100051221143144305473622772285390389295209268530700264984526560344094167430101177574625599681331517664455001896525004694072041067122584423415204067133880968542754136605845959531089463851999181252329973468722743591389990040320492172)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [33945143977044304174639,11419370059213156097181579632702400077412441741,3060255481682175350000681492226,170161873895341973220460052578425642770,4017553956854800259,93547479541375162031011089034168966039680651796387,307104350277216629134729125,307104351286161486278303654,232138551969926839619198888,3549205980934086569,4594082886394814378,3927605124642086827,281713661888850952840028077,37783417916627104866222,37783417958408547639215,2525689065948707464516047216561,2387032527107716926675613654964,19960278086147424687383575307231157,276876482798848542256013238,20041358196074371364461795717685175,2169099463407519565007570313144,272040041236183747312164793,309522645611327484350406586,309522645521233511772430267,308312390563164690628419516,259946208121428378947198911,279289021235282238562312128,291384329711228145885454275,264782796915679820830973892,454574999820965605759786949,411053227052551430178742216,2169124850849731419436969729993,1257893376615922043660958736334,170161387157184804940586969613832560591,2535609513437822187798076268496,3050430545678742395942117089233,3367348035571725408464978878418,132938378350957311183242123299696680917,4129922732009214690340228734934,2268167311384726566704895467479,165508034338067274143738734399155347416,29856964834787577992600490628915161,10304702164991478743359784409112538,10385792185696870026159227760058331,51428197150749594664889526676788741632300460156728283308662748,1263270388984785606976159265425265105313757,10385831800987052239343518724267998,20284846158609854566378692655390687,34156845569442210263649387090321376,10304702164991035931339861804752865,10385792185695836269885367168311267,25070296340730316931745904729923556,10385831803401509677656611004129253,19960169089388443691848181800869862,85080734143368688774363780433075675111,166172810535768285987940306368754327528,169496691514600756586147933799960256489,85080734004719403193737504735049457642,84046380658017714139337868666884159385055281553387,1017785366616355736772187849979763398216596598760808431,37045548195469024042993,696981374102595161235098419262841076457463,696982703573979861394791368157268372234232,84416119897857997621231704809455362042,10884048715314325628384766451984207245547151358,152367255374054307590207914121640978149123480035327]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 142411489477787809502370826997869750482640264141163973582359317511997340548092469765139641347572264035455354312716737653046558621850747172337580531756928866867270102483711612253666154213026046384371561203231110698482234996355819203610380236332870706608604785400035327091486637013027687822705071884019959508754887374843354107490959643068870519443342653059140957222662744584666017664096005114271727684203678665075990869904245715611827198089582317376228093468437058751839355914295191027019862711247297225775311719118843548740036909876802989156791235189882161929026783612982032651894601434997101958197404283432120904591524859772996990945244152830698985440692928860988641035707485405488469438767334873028054540644452216023998765193880854001021701651791989835898424766705767669472142495183007520499382799811983801586151849214996282912767710736250529540213624688029059863509790670220821897382670354189803245107040591803027978851236115169613223968889457399091761007068236334762302513902722811495439955594149060632243790595725958451334764071011103241072069853282235579354681908894698258228327159598931031057807607736988735689044727249932025833460180148328215485730207535388154802288192787531685854855944319799616885816924197829495531487252631685036115072381771065346147812300593201490358870988058416939663153589406602747893856767948481857783601806891930706569939308998016008595681317748591011240295891698550783149023115409338590869098720182893122283561826047999219526179732340173770248775042559548617608273382920536324593300296856511325380656343031130980062778834628783726618647746997123309035931898165307161808562843577194825234254486899491433638288201631995140085504190426897989593274497433465289686318591362280283047309319620736170500694910129324462050344810488960555814030554379615861498791876281380321743847616644150277490083521646250691698733302050452177277908928567872747648561249024597859856836740126113088778221956187651019660974888377171186051320772743293028353049719335889114880374747786371289678631971078233754277945640255099339557116784869999663427516902340306144621946566894998552616558756670724974867060083505187900207701527671535335681733332535706910893157829814478780378571938131957082785092978500293773480875292642898184693870302280039439738818409125285979134696371551086075244220473947235073281834557711139087605622737220610619412489755263273406039702984418603451247005848381944293775190562156462862905503841899292843710568508725069071396166040132393997674835654059199011822170039055403634234406161525038893195032600331861472648117470050330687147909231653183490696373856095307369330408873655078516572592810505439269079487994966242867596750276029298457981156200621376066560162232206646915529520958420305397499894857994335830876704659028401665504820157415222178444736580443204054016558555565894284749179366713520694509197186860641698139795343796712016636615176795524222503944713660115620987437695010108432728815569060706191102360245865563944553526283798372106810242307473652053132898537831629604846040599032864223846206413)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [276876482852902735050088453,1743228743095197694121862144120,2268180609716298340578940166265,6277856092753732308665962815359654832624353725701709111418,2228535090779487476296339366011,93547211872572327642868128201227125694045003718783,430393531643407235837730945,158193710132211755781249296707784548482,2476177510334213606610425716868,290170534041230236980912263,232136190786685404796592265,1851340786573205404646491160354512563904652,10884075942557275600637191778385415789967581327,1328615239042711351141929650579851876245650,144236816255699510408233278015553937557,308311653576219420471173272,1238086333625308026694462644387,2535609513438380704520614158500,285340734711847580704874661,299849025319003227543576742,36602663981590121455784,309522645611292308568744105,696981374102545613409348063619647491842219,2436525943521749829174854394028,165508034357877941549763662685065453741,3367308141019678070733075488944,631635859755516942799583328910709858902196,37634727007558166061237,2386996251363792715008245801142,299841940706251253621760184,232139438260495031362691259,290175847027835426066931902,307095495515865831752835265,163512407106055497606972960848680132802,308312981777786339131891907,291385954105731089848115398,309521760077484977357627591,2535609513438380717723344642248,2535592584787088904016773521609,170161387157173929478655296354956353739,165507790582669788243555286333932970188,2466199027616472814692344635597,165508845664166816709109368794273292495,3050356800613450073411470663895,3050424501049698372592063324377,85080734143383198392956350007671038170,10304702135967960400221123665076444,279811905220486822755186775288039219422,85080733895780679736624040544194830559,1388518230497150359338124037827282993127648,151133585647605209121988833,1339504275108472122020302664357401525592290,1339504275514120314093336072836346551312611,309521760077504764539871461,309521760167611957567561959,3763488853161210035821708484841,1393966071680808192771763265145388060909802,165507790830268679532511307703632535790,127621303969881861491098342743326335215,2347411190672353560825658614000,8563954436618376301135137823358614712854126834,1344956105193903735217760998165697771086067,2693850619857224027070871642358,1393962083753917244847881826523287425917175,309521759915375181712630009,301050571432061099081244923,301049538324314381729177852,3723878398533872686337485447428,89162127075855619837187561506078106772426585022730,3050387024349236269293706846476,285341177433676756256203021,165508034338052766886329406259382460687,24015403058946036005546125238116625,3525789855851890215112350802196,33183923690242615170442493933330711,2317700629729882789383268999448,3050356800613450073412544405785,2436534410725430145571917635866,27585226001109221282500412292342043,295010370147117773816504605,2535592586705838537842411217182,61871822877515958724271194292014609189871693268112927157854498,11419337386788614432134644633703704642472386856,169496773129572119229611571943573561641,3723878398533530359980925165866,2436495720228649482054496198955,1045415228786829455761797949068030960083244,82962884726381081770431831518869366339717467523895843103056174,3892315606715947087957032313135,3852701525458814919160260337968,4011157850487343594347348238641,4040868417629307667988055335218,3922026173857911161597739409715,3892315612915062035000160428341,4050771931744475763144120213814,3931929687973079256753804288311,33102794100192273748222809993126202,1260188561508044655911585185355918483312165798616965436,31885849523972140216861078991053117,1045417887567339584087673761923824240173374,33183923709585428626567723789525311,18243686611517535748265115081422649414880796993,70157475927621364842152951620961866080333196370243,1045417888541014099398050326985730058035524,1045415228705749342203498732358870035996997,1248215940095062577611079356748982358867748341816697158,232140471368281353145557320,2466267943766762339862671663433,299840317266700586930938187,3367337155829698736953710190925,33102090922442304257551995165155662,19959772942531243344146863953224015,32911838045551578390865,631625222361400860412625312357990850502994,8564145010695967387958122796378375657061818708,271842702662480281201062457225521602909,297423351251339651318587742,2466273990020326920764349260127,1822460534305670535827316449632,32616690140372225728868,2386991416988733892787251749223,411052931922660649335398760,2416724952245188803124070228329,1045413897773644867344281700130785151033707,4040782583748739252703300100461,10385792160306032874743317551554927,28558900518836120564490359022723441,309522645683327902709424498,84044908667263852819730422567269238912854515523956,154206026224082752677552954075454644598,23041778053986333115929757148324215,162184315222353895374032518914072781176,1312271049821390833731057080786521673441658,2129479336930903436314551296380,1822452069758609631604950999421,27156904261108635738495,18243686611516318437253807616320365604525777281,1355812571035928406527611609853674123174291,1017742977359174497359061725482584700300035361186455958,309522645611279106643566999,1851221156783989188807646457891859437592987,156867484299498984165461861715700359580,10527204125030692338042366189827826607179440544,257532193477002053305344417,31436620943808122167714,8564166801397063637015568182740064318328611235,85080734133488140559410610212701118893,1328619227943653189255740617620301629366706,11062498240358156778966792609004022008005108149,10142324030199653918863712181592511,38569651987269170992004745027232893841685349340184082062942691,93547211899800236180552425447189447659169339417062,748379827317544813368771576523119140099019395892781546,85080734054256347578266549797810119151,33102794100193749559848082237039088,308312833789489383155114481,169492148225143812339222497221519876601,297428959638095574791594490,28162495496373041794206480222198733162177027836176213013492342355189047807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 149479177646856549643333759203393684254847297762813250427867719989589100760225655635231477665834005151257372498371681940990123814758153025296456726202358368499694377291289343258253932003202163318393747527229983178756131628703415812073668726373887608019303185173820143571626767605524852038345089165830983189803945800986797448759123279964023268669784909071486169784204760569398791733541432048778488029466864696008692221366060803831160258327399821932130607991869851844076893532976614478241470492924761914799083635927636074140834889036956552050641716289918006937581719634645506940350082813058408131358566496095635554086876011572419904686008075552731665970010246204372095903470500829234463417970279675747598325287610521021955691682422844758393248639511556262220578615083967925946875072454503035955589102204429304636410180936323083856163601544955581251076503109108619161525582931813432156028651639725627943981587919475464054933615869320447840492636162196878464905922492042611439505149976508324794708782078283271824959414804764339862024691125037303569162162570636012249428562221402798118260323262286697653921462611271285045519642635676161493008795847952494424432005636196365076040910517270470140334684372999043018113163621211760968579781373220118114344185002267654116414644576403203019299503287851537779600938899675696301687763429082532060229403574942792048857688763562565836297081041682606857559411207397538828151432511828060467631599124396547686092024482321015688066840914401055272123696586276212464382272035342656307421507713840165911004881288147391702474481994608934831207977128302160820119576328673305434260887751072459730956383797619094416933084016414249246613146912935776064650185473135153831176496810091418431917506107102789377289034138979726432095734799727130170770451981788278616719414985674133772722415557386614665291400754213879862425501368660682897115189342887998291778686788807479612418188519142693101072969999855358420670935704551561901604212681940286442914253753726649465287339663813799836614646164638314440386097174199114977566929141563073495982193055871004881548262677530867801124421584554344884846216700775010447087712676217621556946873410202155357061206054778574849059015527299965466273592605788706343639606183920746968758190387917407822839765065597607252924077339935282229105421850753588653728019661319752976732595360056093925774123680734915210435289497750735401618327135706578334402507824994570050859995104085979050927066203414990052604000282269957950992829966822995700755767320768386619157657819791377969737287428824531406187376909411641712838548644822416197392296176389435798594510689694728683413549149892872220082222312539123264292210282608855625523444804844767289715877138257931081414168670212662652892461171912598974039996980111519174558641109239073695961846898633240331572121829529110708955445584850157441516564403492360912857436175127294923784305340652536005488938787612730443443184433087536709421233125664407192002275497084515969091029892324882283012146679999455852259477239096628053404638876850508565119226687204894186483595808298284090389719047317266328963178756271844856677171613990815330893405068474414140047026222604117129437346526688208350369579981903900689184272192812080213644102327618156372791796138602575916177963114112493999289574118406341285275557377737981865133626443595123508022835519310933753519078190145563718799901086198376976719540167268761613057342481734528150632587252617466494455114938139644363251029798581821006522847262899895445409993388769325348681117362582120143505791866957885578)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11107110601842811461836243899350617855316992524,37635645818847963882002,85080734133499023252970383310095786526,46773628212513748399704158986458145880950144901754,20284281595087207337036288879305342,89892877894528383754008434706515823140884600332967,3763492480381408787072150282922,696981374102783361978372254567058719941293,10225384981258663411031096485055040515461745436156066210493,7552712757988553242054139269704901299230664407067864015563,4708209471102550558317183157802375693465045580829874660059,17530454770452222522262677401504685756263604960,261208879300383400614846670472936858337,85080734054256347578266549795394036457,36601583203448168162032,1045473720985308705425324419182185467093749,299841940706286437993849591,299841940490078471507976954,1339479017504862911887697150365171695231778,51428270752457271289051622423983027433770536580034135573046083,91720334842237601688814523602019853862524376064839,1393962082942531727809469752223893293114185,307104350277216626987246412,11196019563385062026443356060421063380442293070,21203890419639887837323418050195302375965441972140626213949224665020048220,1339504276001264583296413718627334721577822,91352416848475843381977793292009502480374658245471,91354067119955417812908696630695399402861632693088,11151619521478932838489831131676684497417413473,38571000750975352895584320938144846994200593439438426805445505,3181589681165445604731537907059998260628724921933602408138243662848948,232141652212121219863552950,127330170322949373566616517811386909498286055052618681398146183309389135317822118923510783]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 66269781078907142036880968020930993273899262928407505642861747245096033311975531971449404410194410953922741423516711876816098349150082981831716591624583129018356529529027295514569214224849515581812604951047081726495358433782597435868567923835361213932141080197614775082167441422389475515560385685822886669485714211861830196674831535010186410792377340138750099813933085168831642588382729618469844017108241817236322995793092167101729691745538188510491692611569446085852761310881705678160445815630163928903302170838062808614853795388346656033544713044839940491293089190360562887922794844729935618617166244347726051140372026566750895293626288573167954120830035935739415527569460040054290668020437336488964906791244341742041695362989987058501269875254815776048494644189382292902353760371169776813467364339926432684987794133652116604819839497644927394586262780049649223349478457053601911974767257369697348426525183548287909936810853302452010444404801947038939562551135399873080568865505883806824004716619943108411825835767514695548016797793204389863571619747050997516668656631475850870478896225221349770143137905520216581847572694335435891695995323227717978636273949112230159117849630023974088586944309258056069298818093716584306209471708033842050518353732150827002684412969153589268713877063517551928172351328055341581658620646863824325416825292009772256706265064671636878734028874411560412594384334013952836962559092302546328189795198011500294804059397886518967822257896189856078855287760243671283649963561401623361010322702311147399355336413279968520478755933561382355615915400883660738863427807532803445027978958956421754231626368231150749897520848633940705402166982992383069085977971139511120475833584840141230872250500040134304902075573452633322993928490943748393632416835578418068874489287614875446769709638642947338628885203099017192886506318487255863638504104114714518363478311350439885827526903486957768463836753621290903232749298464344546654812162962784407112148312460544099421207044528817242289619615793257504363591058611934483736721632897039069539499989049400882345661493765850162659941817104239958533779054042547311970678911368086961791587107831328132197134120852114046268961619983170224822479961111735686154290222898696765009923345026890664973528814725125856842066441305997026948128089397647337344018273867743284633065379070644726996849499984562326457389363267470558015627592527054073597525539498147343216898773480991608486437449274384647240543259975526974292650933602663343546753851031677397851782012384835002965733286442886366043335946914992653573985557525407500007589135099009210081321591320528774880794074556094126581089493746448625526183267228847574364466033549049908019385946087728798941258518911371417452505649560901275763307047679169634788958395114534368219010765207097836548101721316133915519315158148698668518399476229910117648453972205079935215827505647584)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10385831793732464303987615941829771,1901694739825431200315106927756,127621222949191842190862944540588778644,11107023490221493640052469517211762977929176339,10527198677854284481817494464417432044748940564,156867727846897155285727877211539645720,15416453767772203485967539201746204,6277856098236325930569202618258558006978678810719781037341,10304702135968403554446448228345120,303467980349412797192119585,2773168244062731485534551811362,85080734143368687593267697174912050468,3451287887953107535356449296596444632595223057857377839963323593827625,85080734143368687593267697176254227754,1252388663997292364165018034930467882411308,1252380688629317647415782918499366594422062,2139382853702961201416748934457,11419337386787721550499371076698189654020072766,2228535091960331296396007843135,4107678717906167105,1897365583239613547374700581139561066204140197261895370554277813900774492133565774,170161387127454901184569965761446028625,20771653642839366723682220023752021,20771713134087214208962536716084566,1393962083348110575892619962997336149337435,11419337386788614382577146148751693884979946846,4708083741402883973887598672355581310444738352667408147808,93547211899798242338529032671863735721818423567715,93547479525074178318063210034901033753331967731051,3451292827682053364105954750838413020403248335849843180578163508815216,170161873984532899022122862797308044666,1634235612810014163531036534141,3723878399124258614872790279550,160191122354913103394714178018261083519,1393958760278249887178221021078019966641537,1128489725964915010551833495252864453897534347896104322,3783299521305122723869572932996,10750244244124115613556375569443665707565852038,1897368297447988932507467440513401526904969906775639811771646171533628141051225491,5493038751064798616427832187099171695994821869197325149625,10323464695874080297966032236394444301433887915604181198278,49419132258621982994000506890293094917042192375298254526490055,8564145012689565923378682229689880355033720264,85080733895780679736624040538289251790,11151418072323711350339086685565857274980738512,7552712755430523876199200329047419989971406471578446407121,4708200486886075263484637953751858980217136806171339072981,302259054529800367040472534,297423793973223808626894295,38569651993259867140055409773802149925856735255044244239492581,1350403942564537838235371818403174439134707,61871822892486851593758514216493725713401665331351449774532093,28272977364395435230228321794123560631700825433897379657802346254402594302,5709671407344188148541478559973777489651181055]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1873267409253484528734289441213770468135164402240722270013085527348466564940802553984245731784042012936885288421137241981538530048766175104715353848865436367852444215978172977470317901367122672778589565245889238380787646691718484381309298701923612844998344003113593474817390975228070811344879014177647495514163264570507825493927707313939901738840544747543169972468480947718737957548962528590787720794608745530834628480415442983370716417397148127443411979543493280161069544250443196800554774508683619901464662162440311201053524989190000932592820011846014032618130746025141426227135476852076011795949854674684977709062700523304031610602949441628813864293368063063062217874940031017880611727880002556501999896957898763517786420125315589400091077512684626788801428579127500740489656866753981996399749935110512097977155807131407995559194840526403303958364387812964088204126351682807789809188844870611044168577018303241066552494418095569024000638104478927561482561303589372281435053679245559347935833586260320621389958951028118802343854578550371030744375989874730587485322050265543418656922021936425058215734909583211310941078991497820597305360327660580259167004977464053776789416948579996614044031238831912399357190081916080309900573220299623832786582973141143500809680186503440988404476787764273023534149741185099043430644440352488748065253892527343346572347246651337275829131063707905893753068944862999463246092203804684604024505398659453942270957800387427432653412514013254520331785193563020515212969558760942990226780215949532721003670854160417272076978294996319086023459048717082716427736899302214759084353849163076597957613420197710893996266563702515342370241170994929341002629788563872012038058389618756362982465413573301763044933733989874676436452944383461002763668769706140030361752884932054236764958316652817827317821792479155767403419951035026722689486857120756434927985980560712691338325230290212663384101267407844477943239276792750958207159548054497219501577422526915937776582560702962902255084380840760314567140543725941322193210272514691207671831977110694845526118221828605429757057082652566522813544317446428040796417847898853448489349549901973909122190057414419953301405926945964458885625823274632006454121438043375608263898348811120179317673961090306936603707305366078744321974176194976909053750264871290634952940590131064299723680036435019730044813519758470774895221793668914150031354553198299028210211489923704977914340623769742419707689528531345132013590223404553431719143669041355779899320830086698570746683884268207365021174218357706581187761595557072952361340514890602664659025247665937687739890589703278449152037096444217659781898908570766993819903959841358280182413971673383747142899066413737239110818310428757782755311142597680115524169207480612366095509197050170565632399641033209917071589140606185180985982238859068371196535043364016904643227507228580381234173822370684155511575365141193524710021882539860203439021355880892063174441500184994443293194404622895316)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5709671405350346154864106078855704401989477889,162183666145628870042725544627421128195,574732601542172836364871418992261672541631470937253392,37783526016212301489855,30830500685095894815801069962929951,276872350007501119050229537,2535592584787088897419703756582,51428197144763283958382148324556734158773146642990132905289719,5068978472902184521336885029287820408078565453082400627248230677293055]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 438772326590850269348564712712863886197309634127435172481637370075267231832215442874664222436216901339218072069016887786420926349549462624381274969510020216340924487326669782309679897636957825931580405641056585123905728502686697636954191438893220406492013227812902928445817495634024987196807059731854215221709497611644244405004959405144847578660580569552205844754353435442032749744449762486598122572025546831826799088814060035367727175443287452428723581789251427935994365951128079667203765566507017939930932573367009022327479658525721774302018760744828636996101573250352000802027709086960430759843175083345447159029039273305913173235616855896604242552905223428714064333102989947057557412632236148629238128027162918585897816098303944513241957741285933646881134516995144999265235810216244345582286886333509929816019667909863387745089191323589965507944595888999277731790531441730035065655018457460666517163732565613110924075500030288835036349783207846200136937381071820200491645872449156144201610231933827908767872955407753059246307423958651866476275434602106509075174612150162548263329754739106701531323510887406835524064734211371357691416646574650526682193066250530219200297646469919179816568882203902496618821084612572028128442582925268281836062915955928482202630753904051826592249891537645079776177006802674139422457268116176350584339232376737123960102427930382687607851652855849252558866653264330032345228781153331876340159265519259712901557848873974424916203659988994696120432963941189319740774030030031593552887679993839077667904838494367275040239426377745571605725453956897995967059381842414381071368051534840518156055453403755360235662506731458744278237223047322733969651479540408444824730021661385237181895871387833964497362983979610016788564621126825722629767494183303996097850322346847263771368423639547602861244484568466979036734660435064679609908963713067316246249186166628633443374690858590614957365592637268056828310525952252403434951494757166887832188132116063844549710214047982729052138163230705898082997224134497099724295663007242841086513172765001579927502933289006041949280730560025603330982081188491041362251969663592185034468284040703303110267016118790535517960721418106853534929126303288567581769243846720787324261362549798955071265081059860089454964719221411335553988223821086039335249742204432349045003693664313661077873250959821514582312644294113189866739475759703131140699882246012077121505528711025713494992694380872900134424552482945830774856614341097399601240777009797495256158054883544143047143685053385326994806361854895632564189130379408674277864319027160909537618381438267328007126802280293242136934836441255180120121755210223461360686547018993709574224326338419217844244624427940686425239063678326369818303762408287415607831496504700426969351413400321193349677026512612151393775300473026613626274400636682789779651900034411879100582564)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2387027685648892163385697052762,2109697680940103650995024865373,1393962083348219533963760292871635090810974,31731696813386354174048,264782354121709476276447329,309522645052762382226630754,372358007833314454061361251,20771653705709708188312414103545956,301049538270257989645084773,19148862829528684590510480895780966,259946060457416992473524327,1257898213499882300444222695529,154207811155368126830118547035684612203,162184477422205975481192584299027638380,3367308141019678125708656027757,1267801733813660833923711412334,152878502029946001881809438293377427567,10385831804610435641393031767042160,10385831787685473950608843332298865,10385831803404314033122381105375346,11419337386788614214217300805813858116409763957,85080734143377149040987331453011142774,71786750255154611560057517348058441847,124236203214690940100156617822187967494631274522744,70157788263299990480607509934066420204546237343865,20771653702081897117254876334663802,2466261898843615327814699460732,10304702135972683325216325318256768,27585344862694772468870785960683650,70157788263299324487405764427816379472603009722500,2476177510334555939558418131086,37488252056408374028433,2387034943336042646653680756884,270827720116710870238636181,165504464217977189421792259031581894978,2466248598592465264361053759936,93547345410230904598878734521924867844285968329154,286547594045691218167343555,154206675261193696308501428277889608132,3367348036162021218834153351622,3367308141019678094922330581447,1312271049821400737251371363850716199266766,81756933848534357692519516704634186194,2525695110135119783458046683603,20203617475326897378009158395111895,2416730996874286876269943761368,1017785366616355736772189087924638386875330014583859673,2416739461273719729719708133850,3783299521305122776650426034652,2268149173217211279009762257373,309522645683363088960825823,37634672962157171812833,299849024472097779043281378,307100218206544119268911587,162185369996787382841289490529268017636,20690494353107233696700559842617829,301058836564314606005332454,3723878398533872699523302992359,3763492480676610742041685404136,167502525319324692124102191981284436459,280497946928776286155483628,276877220794718876200479213,297423793991242609478183406,30911660037695417774273935373674994,169492148205331934383650076477307759095,93180944319081497982880971539567451175019683523071]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3604176502837870774535052099625496231533539277799156686440933604391784820032407188234356491587388183546096214217938432628289910701440428374326757927150969638499318019086449600085224980602417039580052761370573563786983775321185026478987618945695982972824699636185991014659707029625802472982326971738476241552145868431177849318524201829373201684074635409987328659237239864257044097033045373558902673985084514838303240599223560189275693372485876715275856714102386634949909421309056067146111759410558034803585138864064200551441093922651990385331216322247585752755015530909534974779264521731897066753921161789705277817683024983254086440678730641816953336407746433910114263765175562486820542042629243481658420331959355547297622184111271906451038345410822712125708146498672348651752405044064428829044399088340376397731589831855432299878917295126289503344518357786606414756062724870806508140768498248408091586937090439742535889067395496569779239165110989518428034468788145265862217450384205800240822273134225299332960718268860113445098334290630685415739236794841446418633929717190872069414088701080374659494753660681538432791953966655654510124275256058059400966979832841127846278979427328171809983815878027449235396396221024583254832846326240554613273143920190860626288142343692272009769050669831408946592793656995618239263026370341757106672775578150225438058357924413020494293224761430517320780357307864380139653108736708748316228614542351253011219999603454782259115581423475273989866998873877266990215766152142892345658495242297868290777067568847388237498754526874322643613813454642468537474826729581988531914265450141532043941715654458790234829382743696940923081999325043754659621483353475276654051009612311959943966788714766569039131604746216621110463342030429079867193650419065095821052631246311783258217528654276075244139207241541399558755337708696118139638637080130565448768173498078433610442122168673669392571396828487671117658696174846689058582654146302480102261309842208469291581903000393703493716564471049193391663983408579523240032819382020030924596360774920580579609415875377409497330504079962366001704963912877445484865790938534230605748258557136703747273447300352788717237566488612019437981704591457313515281681066585038261484715620270192948123932946017504906701987489950053133233194312986856832828712869720848074122492086664857213665677730669597721008531599659986549715185186544774165772467126677893175575365925807035554191240305617277481559065954554232429128493971181341687846765854238777324720993653375230384007065514205249212604280405680211022423627064384209695483565515862489416369064709643113484329545053881630673697098515363584114413863290323878429568413727035265488574040127381029129279260366140040701674795172826958323765363499341909494574065886347999496174333157105885672749321927322614759600500408647428824101068478813528846060097559658559700453228156942342710456386547943947326007153507149144931823879033427337738235543402341731627234141146834001816279521747252231518903933803417443679847057511077092361562842749067739203687654559443674155737635673459126770942587575372243260385953620330743630426489657217371634818221916)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [308310325320554328553400842,20446986576275353113516451525831180,2357267558304716979222925650446,32026880723170248698588,31140950614475461438173,20690147664607154918396022307564255,34535710009978527066953,766340952403212135318674480472264503731025745825147723,309522645521136743473457996,170161873905282970235151148285258771286,1393966071032078092166210362582073963588441,77468150961675462498406110771326012846890300517210,19797890041791246993900453969013595,2466271569954772120498770586460,1393966067056398993680259463266605144746848,279289906697023172663290722,37783526022810445785958,18824057038719933631408865756588903,1017791214406333026447228085247235521181757004785003371,257527913670269359289576300,226096285172231957805476717,33832327020622881016240913838123888,168832158963307725216412276643376147314,1388518230497209830032462206716756895017843,2525623776427347999349089086325,34156647478486546852604745595628406,127620817192044119705560427697861438327,295010370147117773814410104,308312390509119293929663353,11419353687772327221542812206606324952766262138,232141652212138812049337211,19148496354543554003092665999436668,162184964348604982543017844058986261373,291379459914890260707158910,232139881000369397924506495,232138700336730668893875072,276872349863315540217834369,276872349935443502999939970,291386101679608872731814787,291379459914943037265292164,232139881108508565539531653,291379459914956231404825478,284125905177403645358386055,232141652031906866024295304,291386101247263308504247177,291386101787695263788706698,286550103253245176680164235,232141652031972836721961868,286543756852661700726762381,232141651923820474967403406,232141651923873251525536655,232141356848038860350172048,232141356775963674126199697,247858129832294062021290898,232135158129456981734730643,232138700336664698196208532,276872349863381510915500949,475136182460442759760325532,470300479181984243061500829,489643292295818309856799646,494478995574276826555624351,479971885738901276459150240,127620167996461131911213189365128113060,170160738060650326442367500825853832101,4050771934844069234673156008870,2327604149305917625493532060584,19148862829528684230178511718329257,127614001193071883220737512222996179882,2227012525819863090485083937539107129469867,276872349863344127520156589,232141652212138812049337263,286543756852648506587229104,2387034943336042589456795315121,152878502029946006309082059179198262195,2466273990020272877568820816820,1393958759223435822679073894143108028836791,15577900838654786720336648629005240,1236243318414406206763265006525355989836213385880021946,493270070439323704448003003,473927257325489637652704188,479971886423562783526235069,470300479866645750128585662,489643292980479816923884479,484807589702021300225059777,493270070511390095652694978,478762960676014545556220867,127616029998616332367294552665055308740,4040868420433627166531104287685,3892315615719255397562290449350,15577940457572337426774320805456839,127615705291866770207005682755231722441,493270070889756234952485835,15577940472081513693895267054529484,15577900837447484358381668963331022,127614163808926223946007111551636614096,1851263690213724078240344193877598519569362,1045432511915256447902407459933029994900435,2139948092096218569612143237457577560157140,1045432511915266371974460676423925157899222,127615705321573701272928588130626448344,70157654388041425697276561763165243890509867658202,4040868419843187223391062993883,127614975214273275823504801724095736796,8564183138939333503914941554267785297096780766,1125496570611650429681560683874184970613378456862108640,2221615860157243800842320341807430035712993,2416734624242149630103517408227,170161387038323221750367610713436859368,301057655846588688633408490,10884026937243816481697589070641883358520159217,276877220668611490638081010,301049538270257990450392051,2436492093451136588376252820468,3367323858974046723131675651063,127614488228438632829233309186500209656,232141061844136718886513657,421300193063317641221567308102939969674203700679104312806439037951]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1692739018919487650886236701397055284120846373393433238102181535577171355507387562885351386244650388069591217772718915975104259979450854389277222229024114432365052864644756973805040789888103860420155961931680039446685796985709191452881129196170028352340164532851561384449507678492422288028145746625030760993775724051004325244626679926647579114268389533720815268351143108287781565668982720266944502012144965637747909272076201314949542957830059786715503201946986597735495802049488191479934464284445917455091966535373577553168246109651328115353492962085092446507845896745018512346296641940043398882832870379316836027558344711581379474711412583565236591483347832944118799629587483397203532994077483840945315506674586467486003151201143538714879433878668214391735217479577522294216877669899026491210656841974952123759521408628350826326879172975136393358106311361215179952423185239169889958844468197819669823828475405719790642571146846425415378560857066061059903679135274996824714125766200346858847376128330449612198476798687219835536529786280450673564806866014231293741991403768920288234973373215737220944909375068451230353654232959229574150887194885759594517310704335899874313198041747128421101848177575672000410107719064922686145137213161699454832465055973677485591205801844043792425725234285087201878169719481152334230875569867472664431264752627696307673888720902962749371567904344052864419188143551869466669384493080668447150823413242177020043044731854562393089629570885944043462035818361797910635396179742176151203495100504333958106412483977570089224613632724413665983161077587783104000730573961233478451950355252804117960603023704752547519946696882149733697428320785947672979440714254873558555755956788708913883977192244852611088936407955981813852220447027096919791765760587975462001148754437285793661321470260789439124226642124703166348179155376667174037186980281148899200608361006817480517038213005299477541450632804485801948332365112995229288120514372117777502610898226448376171064334603462144520579621934783378051840359627396624790636217665873606353125102359412317221373753227081033623354291277515723832285398796984440583104030887991168350087874836952150841009106542739412754001827669649066827220399620177638155974962677385763708908036914345787234886115773562211150060775530111705396581015056845750094655090627692356622263426105457958282688424011559883986366482540704398449017702055914831828163898400640047519795327802174049281146233080829631879306643897448462062006302074385416464340470122028709826000992046570027493067884265206645349415612034646278211835074310102934746731344444155715945821074054478460344447353015779568756708960163731476849897176003320638695667316180495410299095301150834122262318280449695345861420193303908577657759367880225832432054825109288148479378498837165940532287307416072840968887860088829487115649196837843503834299469464324945214615128187820595367227765057749079475404605308904599018208485912489022835553113772520585993181667819106575180983024583832114049230788948178442778830101927842681331390424967977960920517907953579461704218757971568384744356993578852211788300210320285852828266648292060364012185256984457924704039152674387302403579794738216538739615733580839312340871745315515702119629789377940345052160228927919440342347497064862693553964338475692377446093304123302141178515835493173474601056547320972569821525563472647338491626)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51428197183692207079552774065752012161128264636970705068403791,170161387127454904431341037914886777941,2535609513290716693142194072663,51428197183692207079552774065752131114594834913637649552944216,270827720638989863851306083,170161387127415005894634888052086942830,154206026224086379454813632982305614960,304677643065920479614217330,2466261898843615327806377962615,37634672962161467305080,276876482852898336198143097,301058836402119036642307194,308303683645916501410688123,3763488853160849721467804200060,10142403264407387126731452153736317,34156647478486546852598143961934974,8564183137609780791461230123354799455544847500,39881383658228796870613430416479366285,304677642777650522117647502,34387865826016434924689,18199477126408141216507542238104314765246377108,127621303969881861490954196747449248925,127614163670260012813105925155257986207,309521759861331986184187040,13203641920893782702312004390577990345501224101,3783299521305122719464814521512,766340586670990878754518546505901935752394149294255279,280503998127444381971786931,2416750341606096287780224249013,33945864616762796944568,270827720044578493034310844,309520579377813059704204478,36750364191117461695680,36454369591613561253059,309521760077504773130824902,34536232493511633546515,291386101481450489127513367,1393956765138023519500501265801823294074138,301058098604442271745060125,170161387157184810844229640143780195616,20771653705707346554660436861529377,1101551327785593688363608201790915076227874109570952490,9318494850471194658385096193285543123522896423430248115501,1312256427664400092339601685364541881330991,1045427858481307711296718567406825912085810,696981374102783342633197795423546388786483,20203726411631174452483617416293686,2773112635984218767575747276088,406213244093423620266143033,20203528323086868904244343497305405,301056917940763960295828799,170161387176995478250344712992152628545,1238070616261937829774353149251,20771653702081897495618820637732168,1045430516531611470137142120123205565820234,301056917670499597967961420,1393962083753946955408824675698279085780303,270832296386564773354941776,291385511113582564570312017,304685909207006681147387218,291386101679666081696853332,170160737931882800068621463201317793116,309522645683349901532933469,11419337386788614214197956812252551509120068961,10527149665894360944619353851074914579057618276,303472555520296030908198245,297423793991242603572079974,301056475146855194298428775,3289483776113794916867148972472856419901886192824841225810683182984556,6866253562329629153639882986821892024511872683933952519537,170161873994417072833943271585253174643,142243623378374543142021697936866422132,19148892559436278196900187464543607,760353545392103464310180475352255887368783215436639608,278086146560290307428068729,85080734143406167983456963770077588858,257529536695482281176870268,9679683231407135293246174208535386468493831550,22068024277871707647563658317737344,11106996253010550881711366752464679293551652234,30586745259802043801457001245650316,152212184260128029954776365501509545360,153831611512212483059931071643704397849992991780254,1125538957013644744832531775038627776122556255750991264,281713514260855172467010978,127614001193071883220737512222996344227,1246945478032118443336181805386779072671148,696981371668339543485387276937086462897582,1388519555343660397370574202814515200732591,17282514677053410103883984028052912,301058836402145420894842289,8564166801396982507377155199443922205211110836,23042055352555132662802367977926069,10214901110852686051245097431472752240321637820,2139948092096218569611110345890239391641023,152877447344653870125252154416424824256,127616030018433044992785455034931359169,1230588659846763778770063463897518984015298,303474916703537465730805187,170161386642136465275227773209457733060,281713513864487812422708677,2069001871613310600236152527481607106997703,2297896008576269410524477959625,10883961594388574323194604679529636671127268810,20041140299284644023675157152280013,11419337386787721629734789950199680553465556457,304677643984516255467875819,421299188530859594013558770559588716177395989318804692523468336626,6277862087835634368983434092277814803422565875937127181816,127614975125129501375487971010482810361,170161387127459741757932933112692878843,11419370059213156552800339211666936565642309119]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 65538108678503116950637038368499654725833818441927945031369173313510873194363548314972670762585464770315816127134362669267287549886705060293985422010964568836236934625437365202179021312144780618493244668150507194082561635874570961075118236635285443168243664324512316683194929156276047918101215629296245646199707885822696680421289091179425578806660349301224141309700430352750914783058222864332749997460101459364445105696135677229389225426655544464850314313365912462458980520167072277539068420782383085206858173552065056945920128287271508226790360255117799161540918453576840168032967341330399206072880621206051794924226099030329915256664047520422772529282797654634739619295889261903119306949060622410289968280994557238226385319676873078973591528844512157540396209289448000703060112415344141197414435214007258628021011584286329792552946315783099381959757524913882630451802344133569604828878128445965071974068146936835152967277666087628143520685437419010148190628587083877787869981547210962360451560046616069093920430845754947868015416523880713529305075238293186966266142813357145885746665062417249570798930859891897849196775898879873680376191401781408146749552758300382450174347400384979841298245839873837357931280362727263918122525846435950175592288486764349564024347406886999190456463530679904203812984591887648821958847017436562510188476395368211891262364554804834989697349613912331826346368389563911845746882289057706202517978798452689744206270691636839530579693534274073845450962926109878286639309196713014741053388554055348532272944194437981682608223695276801450010282786663831776064418194399448276656889291136676487727429877470098706525227676372366448812505573447440801062267555890259734255513579534510534067976247961220813170035774636470467533473661586406412029863046387712650813260395292049939230772410914987077369819316572176202986203826933847420282207956333714331966051479071659828610696302915406478441853702895111073611103575718067035273010272482751283369295689566539422411142284626825286493841293133941482759485043087887234061783160631572590314859357571167912639126164033080724123539008175663448908185980066833138015267307276505940431170709665707004905209166578115045292843480247770345139919401930385073663556194887013978748363368740936074031663587655123309183273993507116921417363712841438402236831731708046928159511382555535150997410026945366456075342037259394817303501092056275745832976344779044140959299134156873935811859830791775273327742168343510651475372663437714687898830010674430502332441876518403990143619741832050788965258157198703215266648779448163411057006611002444210675601606754945452269060899912230759173371045599106411796718674616264981351717411866297346359220993515456374204190852480878505853392328432948187128836608707804520830011033478993110141849178852005208977956495838999000372624315957213171697515230840612240402111318489280458640536740629512426140877329811526214358689530610913594760422677625092514230008395111180259759947981299148898879526948333594476915387035584794760986642217148003075339756639414398601866076534929295027072261825359498223699825859792101720367241698489705075731999277612920816767716879555991818147632107000142061300592687824276362290819908059879396736151292744522620845167754612534732734394466686970481008651809229631884000538668375917396305221823902686367306078735047598349627230451673480824380)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3763492480381408793662777601941,1388515571878800519791148287559465268490137,308312834077754950122188699,127620817261376015903379433616963940252,628656664754946093489219223586450998534108181473647518851435081629,10884048715315299421755620849402289780759605151,170161387176978552846058154232874282912,152370109874884239084774085699173937800769054879651,19797969284462789176591503024598948,153836785633552338595481368313203176173589721558950,1355837829613123006331803457340462128443304,1089031195451081914549997559290348968095659,18778272889674375373541249253842253452978073526,70157788274191020145398969271999846500723602665399,10214977356039682403258874383018677429946298309,2317695794469326204028762206150,20284826335856732030056890752544711,150218342266450655259886865157568475080,37044737459567378575305,1355812570873679042890414234313295125688274,160187552195217399305968941726726893528,272039156062756743654944729,2367224277700905151633784057818,19311191453972050033440985976942555,20771524945434970303965188069535708,286549217142820971910410205,232139881000296830157074398,301056917274132237923659743,308311358410205264472977376,308311358338147670435049441,281713809678976314161246178,281709381793815301483147235,281713514026667976542924772,272039155990699149617016805,766339856143092529073408997864711247083953949210750950,2327604146206774641489642270695,18256070323517890667673397472800744,288961608167623002966470633,232139437828081297414205418,170161873419966953063036022318579068907,275663424097700137112973292,19148862845247819802993957906952173,19148862808976945585028374506516462,766340952403146776513264329539211749906984493361573871,20771713063960809682045636934905840,93547479383484143617396732944429194509899408617457,170161873419966953063036022318579068914,51428197183674303550680107617431880579962397879394746084798451,286547593829342485469868020,20771515041914656020922988876541941,162184396411409803908037656135575023606,304685908342177009932185591,133602992289420183425038854721934209016,170159439788338685211413163183260971001,286549217611371267902943226,281711300255198967276515323,162184396332156248638394712743722627068,18824344281917986357102609252233213,154206026224077914612532754993582059518,127620736062405704656156827960338690047]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4725751453424171445516244102821350337937399176162418671617578179143974230771728824372238472890575433789481110068605589858584984034714691347694863037665578290129571595147907250430929786440891646749958540196031500025236183621569674595880599255195625767310146079710405510800114281020615642529593715150811528928464621048441177195616255548665727508285170118546616010705553201435101034461967832122293996452602455681542167016337262354396191820341140006231651125300454108669773967561287948889058005684448880351434513447460845223463684015698927743328049938623662902127387695888284119049601436755888224807434004162985337975799535859490873142804499950850319557310342983732306573080824988075586577097237434381853864908966178834286520124204001343597733023905228652448477102806822476499497582859848651827935537862867386103896141348197619075685036827287234822029127936970589017990217929674188063827227004589123609146257374382979581574657359276946002339100349405206426556267307580689314437867312494038963748527086856179224473668063271840094040059455154278646020539104762942951970501191027796561103079491080246362335763857615576889292162503551150792966078323472768906186456615326916825405868408589942461159101607659948823636186398771260043815507092658084879203006639426070666112737311116280134170050670078622353507552909923207974836168842899060549243602749600071704956348660837364390604880552891528057926578065666553529704204428835807325150273758271160556639323756680971265334030555433573597917945680595311914390245919929694501704540461855558377491082754481018549369511403959077904020674956744906933878747811555078706224683549285562992434484656004299554738923429609510872461837031883109456365613770581341661493488124047616992839644347880186498847355085918405129924185444408168409223154484835672032657554451952134369053366727706475739232190236476012234461275593278971382841050638333584232458763978385494886360831081422872994139726452167531374438602224507361763876134116310185319919243841979421224391881819216149153289418513667127341391617645746505303392562592114120797885314971628634625545167381340426098711258398654127767262983051357429207284276002831470765239366436889779451530176804701764060791176417121618231511649396428694573703041162804963331747009072588933169414338573203210380455283143121346251382115931404703044312848937927078437634815220617987305400255486564328111746225481367122406860055363751359029710192509135879388529319423814104234634581138807359553683772745933231625347155495282883075179382187148963084697465609370737222107536466152600956949663047182082351547814653279897270450176081936298325454953377891746084361079679335210501923802079217907227728499150725486498480016521695405439647157868396161111813496161846074480268944353177139583452676070285651548787308670069449123615280493537574773212958137524333787443334077977726719994198578171685571793741225153518560360720175941169587021250652129433332912754566046952952961001132476492231192738489299669345887616853380882769469249783521563184475564912569650360350034024209522756265113489589711964)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [281713514260855157166190594,3060299011276903786747347775491,162184396351992309980552058704588976136,70160286262581485178596160990421112574509640462354,10385851615278137120480061341610004,499305107032317927720136728,1355837161997308678239088634889386070126617,1339513581002873390441858868240638332121117,15578742755162507290432899148427297,11062421990519836482704572960341127273558061091,18580588895312565709721855768014886,10884010601031585976279825414829134669454258216,1339484334579164754339614671350372730155049,165507547560195679483844701325791080496,1241477690801010660365193401130675263025201,92084773446022822899402165543179538623029593419982,93547479541413045272299686260683597279861761028347,2292269639852829002116023942870511641342213,93547479541387789940379772859098424945716434481528,1154365404869250423395879088706357092594041,93547479541388454554377665317034876849246574653895,1361291652891471547695091394976155716039112,8544987157372205416722239081295794384818014949855809955363075789939380205543946734547992679723519]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 19717700478009467866601973036648944339544091989036235334882536606288674994131844284028573953555658172503778851117912563952117199450688146622062040748399669049222136674095123833522282983593089704969073859305055635333893058652174977013109801830620830924288319318307122413299053554331479947444803016322912199674084808447311301471789665604946934692006791794294328189181463664219839430990092697702017464591181797376804136296616978594581532688066623335976522440542381033773110153546595518068468159716341526755407883806509421719176577384971191897834921789430551058063743888923691549610762613481944525826005314770715857021951512425921700668476278754752906134981781708408932947863999105694888093257714571804075356014390311679383607161426758854869271807322321562951673387715585729013746811571296736774910291130486808885968898618922164478828816871401968881957630941940693077200929012704474772362877482195439130516837116642957213318976931456547061440251539644489552022996917500661691554687255782214508245253026099667100420142792141761674144375864512207440668356801340977746665599348184660128878598482201376444711213563374887643581426693098244972563991681620818163477321998749417111472635718390518750474345408251661944409596333067286298924659107956495540593734490320546837217363549723152666588920091552731180586686678383771208954269378498299074031612244610741446491446948258857521642304905257320127886067878869728763926423991560964651976674540780217656846587912518821221019022187005405295402937249788076324090161389878864618668907853205519858161030869917341140592793725965409483857390178829179818908104021747312203867162378129842763049252789588327113849870729996138688206747058707677443579929404181598443517404565179350272697802424071314213651790786026358163478690053322051604350957260275762028307499951165652601571279422205739278516024153186265733215786419678917856290829945276267953033458663313168392666177812826007741877706752386732470603887558684630573478699869899082655854597267299696806054242535073814293462937844307107569192787167239087278300485244849346689042324576088879043232057059855524048154463357441021384116538766052190488865122809064226302184619431990855052900081089307648862763258712162017758103950283495672672981116533121082289492828329330937138831584422265233029720205212093877295797192689258190700987788990013703950753317980674829027807315402208719646219064336784975180028740774088994193654276186168673206463680864273125543367707305180919777427751055480746680214424132177864927916138820067635101518819258239803213661671193773464711025623676220398342525992120845947770399322344623123013986489085455769132169920658270892648805042925367140847629006089156905144781444178721579607957453005466206648095315824742195141176438951346412595013693942378017915215893307699067533701553474539486512407561111229494836694144004291019310941469441356064283915646234173888702669377782286105439863942847368444295658995327558545835262)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [18337199983697589753401932745421339,1372170050995297886870301808219343631856158,20771653708127116943552117815128764,11419353687772327221542811763344035228452565693,127621060650284005725586764279739462341,1393952113407975449336742021051266423468744,21203890422931499725410845795589139577529958489226507821741099445822042848,51428197183686361073003450454079326278797419803750351433020139,766339856142912857989670449755072733715992126310757102,165507466064124594363943468190943687407,1350368053002934120327908498618140164141809,2292269639852828987608914107501561836253939,295011698492808666714125045,93547345410230904598878735730407731413965490533110,11419353687772327221542811762227098536641475319,2446427047164985207846250492665,36750039964923468755706,287751944694438015379026683,18580925650067413773194781372986108,15578703124154517507907668822864637,19797899942890167070114329367950078,18580866232573486287597350386938623,10385831804610435425213651778188033,421299790445990354730286970989409773805619273003362602091291783938,1328614575321238522494210215934316895023876,164844231270081557963657577983120192261,85080734143377150074437397927974023942,18599866928086454966403086633127879384866140935,236630168445999530354504638092465025800,1611772695421317111137172450790784971354889,34093708813911246156555,33797732151842458153741,11240920528188367407839731811158872922338505487,127616192297516913063016737640993960721,127616273427155327669698433426777748243,16771205821806943858885179219539083035151217431,154209028426805252017822859479105680153,16771837428415488374680527273848826177115534107,766339853600611570474014424805063971519359084951155484,766339853600611570474014424805068546816329906580796190,766339853600611570474014424805068842036292679971549983,93547345410230904598878713961034691966383770481440,93547345410230904598878713956164391218763929531170,766339853600611570474014424766378345291684350264062758,766339853600611570474014424805068546744272312542868263,766339853600611570474014424766378344949386589328093992,93547345410230904598878713960149248250844638196521,93547345410230904598878713956164391209967299441451,766339853600611570474014424756706938392460758763680556,628634169093713771455397994786476255921601740848056843537245713197,6277856080696209985323127223084635487765217155328039105326,421299789931014981220491670063365068888938824174496503866177008431,76737569469447481867114013035458517413732262524508531961279280,5149771113215703215762620373290813488509850621731561310316279607767857,705972883287810455436681546366667997068425305119681522219551929138,628634169093713771455397994786476255921598114513319890404099666739,628634169093713771455397994786476255921612620147415740057432011572,10127496873895394187602431169834048153309040552546061431605,2268163684311957701234832454455,1285058432355328686190332349889365841163064,2535602256783869521033714217787,460790293276024790528223875157314373087224116453096371021440398144,232141652211881523107214145,3451287879114874726158267761164532491761673911502469190884403119567860,696982703574217565228836695883056333894654,28883389355890008650011869976867839]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 315219651589101072541588331337045162226889094834622643403775311477787251996278316416531550922751034640852947402584677905214779199573113657635913355860317437601581390986371406449325071441796293133989873710182961161355224817816586132736652678810875918715625694710794069254677752124201060128379320417009104194254069570795755011968798947371982626673703999045987184769120801339801560945351024713378049170597416803950511014258269819471261343394640007662445197081873191729484094617176116487188414815906180500035885978283927073766577740351006240545370175487017460659611409007254801771279078489500244657416100569032453670065568582413739922321065215746318189632250734434650718168893101688583638780573709945360705243278498468081892728404609652735934424970797960514730220704587902254963483571014648120465585158643849035306385404418914539620108510626256096678957147641756909392528683167373549644139724642730103532830890611994352408577983295556522688661162278724958712144640415162818359654725259190477722574279824010785472893235287040184015512098494376961271951116228459323923948923486062168233266834497223665128914328978755184325225463234530767061585153519449448100092035213551196603167901654661296297169452919602075865915712945399657685404653439663213663029319101738560986921100608316009686146492497851174398175739914644366463514873420223990292052012349529085658690784756873257159363031059229551799983924185116415304154215625881874576059626987290039463713607386932136673662357854268426098890424810651613888554013600269791149575222315310757535367501299399047024946557870604957280175300848784010488203056225933337911495510365048567398526101483213021617588879737336887387648422652379422617347215643641547844628050931360247246341662028430520444213647636867614527592353954363105398825556574841711651285186071741677137671313035561055527453443290360937515885622105266468571593327581296413921758052326313475691587504804966404673332732045634338739256251801334322962106297323307005664849664894699440511537242908122469239961369444073315249916225285338178706443490216623719230807949437234330150135086088027206843444326929067884539080688843358539873654692107170979785163832314515500107651602749711236757550094336096789183844306854087230906300778947530166446945970077242706437996792819574344206015421934974405288000144908231358422868969712261433489943831090626558376230471408804186352938330047372767191190927023998628245406256048389753165411134297991166028261414879562482111463664989699667554282796546384537044660151283147817465728079394993026212651906845805808344456445373778239994973650936108860229159662297309456316552526686924993142976789923488597660858167252680238247641284295428372515623367296585767339394276375947901799705528183786571019388438622174708989529705126924864614777811357742328866680487685250719510166657247142044214382099548764683769563409668772316984638613504155418400668653689320221138215927241788083787046700182168143895538270133773695683614252456072284518523682847360052303098371996364890548305719034820266433409195475136803707007816421341192485590253673479644927699528524293014554892538197100321)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421299789931014981220491670064029845185751209900203752051516028017,1267801728500692302524211704951,5149771113215703215762620373290813488509850621731118588451909482034336,19797899936848342291484760625656998,68302419764418047686179894188078219913636633962568038572766388,93547345410230904598878713956164733523125961929962,11419353687772327221542811762821617671677588833,93547345546345845371546700280369261757345265792458,6277856101157366723318654594842668474869546456135089698294,15543218855183822664321290611790503084625290709514364152025211086933041995900508878334,70159572339252749937379920903520708740894769985023]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 19621106202762308448538566897043537153614981948133041090423456082613316892852620656656238093077187463457586370798500392861909465967634695506257830510130516871275771378381226900468800115739917153851791587947367404404708478853918393243191420523096409756033290547890592008047799147932775654628858367928899847218832857282210355473460807865860580938176073243985425059631789495806871543912034662033661285212451927129980926508891207135312881799632706811015906563803295317942462124371172647142512476950145663806819278387690300336992708160071251124390091690622807377020152397239743357119727186403063234924710027803760283456635727734361754149059684792192509096649564277468649232942181449282892955557957880248872606403514136407315191038270908020718138361740893798308957479803852815975746162154335088698800883067529330978129552226032571845140744048627430515208866047293855536632799326220567395797941602442334269354210416221410556019342620782854129465259815072606749692980706763087546533023493618266415161175357563459567280735769247568607797756619659952759694953104944749266270838925082392802616160472686246968391033227110224050806306665860849887895467901229805923844610753561183597438894044948422107287669537497916041485022693807935332122749777099652935763005765453548738068690849726069656910024632971377268612920730385923935717547416219585990230245068111969909796441992212836714119209039121230221543925196435968332096830831011684024357933435925710694515470818465117849772664266240321959565226377492598891795892055870340329732662504098644818932215018031609488951631133898081655958421920969881372429255332147531653675727083181180228990419674679729608566664935631353708208401139994771414133513189087320371374785291723052117977786774571693033492490010733864567428183779580931309199188091955334812675490338663990577522920543790873737252142473443664331142441263010001488434928224609064943099113681375292000920167310409585684106997398857639559184540164145674984900845918056432044152286585779904286446624237891544530037833465814274802698248029443735505479669535622678843429338530329468235267886386016467399216135501168478110294585798073258115265151537954186148607343327201025738307126068595652430391955552813531420509600842598925235529868511164503147232703154324946523193243113705584649449062372608743322639199279961914166353969267226868407038750394536418066599519095851583317474873797501018044799674986944151868918856305357349311561073655720805626937109727462508637210380833534674424988695331038930974757219067832783007245471878445167304291959026684490580179320879272141866997284125788395133079153956504923010044107015455369147495237392590025644593046498209504924653361423941844815195928799758992015316925200354482963975121620460039259972112581948036574242883456940125708345361702785885584035130509160)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93547345715125899364332178158203067043502298674835,61873392560051821818350863681302773243917329030502648933824235,736405378715251186172918918020446096955756112003479278,51428197013063352199767049570391269060524624337124325873071953,28272950341914974954505452928177358074076398448719244049231757546991040363,766339853600611570474014424788144913020892053280569240,6277856088003851987340528331009503771497900255936064174023,1043087760456892061542302935143608346067303177259688908381576839300524127886248950627363108863]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 588653153565947119524794151224259507158956540973055969295271100082585127533476410074540392488978016393450044846714748990697635300532195033049215490658255398942716946609818262212820751345315491286753511670117848812223611966874367960280821580584504108495735416326813488966002064978076826523809196518539705876699630376857435250923016919612781058467452960269981791085855203147284157225634604210666244425634269185556225987894021611911692600500320392568023812153418284961591048996992071644115621121981999777680228475448847720983933451585793732301009325360806494014669237706534271374566664948097048702467430591136388278928072983442484336463753494638736516554968235798859697683946213198414236320837023257109389786838318397244872979225448502139088233200102966289394472854596761619861895087161203043989293416929318930915475096019390176043339737495359416005490520821670267318329871213712008542983962943115840740263653274608341981047009035317103233737353805130728268136996864968508524939615760651831711146924149240654630319876560754868750957153581381578257883955959026081353289007819983159558447134548180752481537985835154886433686420727509355217885136640386151839617540412672961191677206467900152763869371235830043364439478969974103682024931229516339687582024936966387844572773749960851512451166999409805146859185222383974371929983382431750748286616326184161868363251276182966082914608004937645925043682911785032057156629963404041613385366351155451901128626771568715519599613989271284150367913376251204487048044838682362735183874063575732003768630614486749036899894790810729732026183717587577707484973260417997419310995952825291450039839216548342514957965495048773441232706428976328003878210524124218505339135379737519320363485886610811700192665257826274582456993969784641033510834153276790325359952036313258256166647569203472269849964803356018938509156168752160595312227101833811628483956916085534680749262675774044503660025959665675299569279983071433571060837799081112281849036445982441218346554805906889754477762264244624275254674103778130127082069124601939834487721099072207795599749364423313359784549958678639800499687678969582210469979437824595242537094708380597056939108632509286449304981935151327436348603591410059983237613527248134501147264714498434245874615384527228036987278678562440547948200311626187934114653488053906205957769305086148414383091709903350629003437810612267025874271777695007016646440497019939358225731175129326259832683264202113580468546081212650218636417127687824227522008449637313318762499704459457398649858605171690196269647832858012585875357857508323745117321711756183182866692283947359733207636863212276835946457718355915414991273046125602251140827878407215948987029143533576529149907460082005769674288756680087544)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393964073214395412785987763943737614318049]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 482 s20 14336 (Replay.Compact.unpack 482 14336 4012979356775260066816970837905654238261694792661370160540616109855257116026457279253787399533031221451331870232143415529655773111729773156197084084738630930886338596917186355993613142020711158952910088672943231434034949258358586138884952016947856804407253979358556728827582676063414955721380839820058147828700072679271989434247893682504772121412159885064744193613482607751944256225765992344929473273087653316893318726322488171368798914324909868190285475902253648644695733487667250209160017191340866918817667084909375548711480147177637097140616203054728464823241764670281886279491902246917515853095955295998639248850270011838845478262573289705856927232978871567920134045667599408309957545200030404225713571866735281562705114530695410089704299488912399574129011336941626296660182257118310170519248454570053503845552128580925846622122708761452805064759258264010494343203962638999385804143795834152377578760904466828546701569703789988203448837843327045612558663155687603130648320773504437510509223591328314526402909555591416333567499393909796268316590696444046984926881838376380450400647174992525225769794788697992779809302698249801013846527194624654245701466507334971403806765806697326957399521147912756406347642677512003436532106901049909227744341524541572339781253980205007755549585031661922770379884661398140919512866251643882881278285254902036992400515177733028878099137936061331226870378339642150109372917147022194413012584487050650268651138746360262257785567490894728654891618595449761350338544287895091801028763521152003756910051466964666214823007925402231430404457483893231107274789486309568614740092613920667894413576832099852375206098228094438228613720506264084139580696070647184104783188664238969785511924960923623827098375004330733111155090058595509017843338088663185763145218195202283116122837505862666174040238629718940438228791099992321629253192005981787862643956778569203693952507582184517964092569211424816597696524913555166450452030540646883416622271086203985538647850178622721124944813931348421411927500312593606177825648937627549194091012733261956757941449770295286218862479200981102691313958084779574054961698858462988870118144257547374812187139423747948091786008276867322530962885731321774349718588968153606651892638357189846303918167539979503956708206879708405023616163863987124972428234713030341286521604302247564975080353454478527702078656501803226592126716334947329194551678773440067678364891300327310021224831759542952694943965563898600908310872259903122446984949998902095985081527587719572189416278639776689669116984631685683738895628350173533049865498297727983289085)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 123029094814648457644814330417690022690484538436431896361074195854441637216256 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14817
  rw [show get s21 14817 = 123029094814648457644814330417690022690484538436431896361074195854441637216256 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have bit2 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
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
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (123029094814648457644814330417690022690484538436431896361074195854441637216256 : Nat).testBit i → i=29 ∨ i=44 ∨ i=64 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=252 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (123029094814648457644814330417690022690484538436431896361074195854441637216256 : Nat) < 2^k := lt_of_lt_of_le (show (123029094814648457644814330417690022690484538436431896361074195854441637216256 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (123029094814648457644814330417690022690484538436431896361074195854441637216256 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=64 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=252 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
