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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 84122371432581))) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 41232558546947))) (.fork (leaf 41232692764675) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 81000834017446539126980612) (leaf 112709673787525))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318))) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582)))) (.fork (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (leaf 14844950634499) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))) (.fork (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004465171) (.fork (leaf 46731190509587) (leaf 46732801122323))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892))) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 47830433718291)))) (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782210711))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 48929945346057))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 101715094462613) (.fork (leaf 101715631349911) (leaf 101715094462601))) (.fork (leaf 119309428007063) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))))) (.fork (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (leaf 1269787) (.fork (leaf 17044376608787) (leaf 50029859676187)))) (.fork (.fork (leaf 50029725442067) (.fork (leaf 102815008776339) (leaf 120409073901723))) (.fork (.fork (leaf 8043492070650799079562) (leaf 51129237069845)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 86441664369572614550798358))) (.fork (leaf 86441664369572614550798350) (.fork (leaf 122606352326811) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592727) (leaf 7010483411371519295630))) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 35736342749213))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 88521357598865) (leaf 123705863954585))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 7084274890716363292816))) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29139809902627) (.fork (leaf 55528894275619) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528894275589) (leaf 125905424130211)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125905424130181))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 88859811120685952352403462))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875364007)))) (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (.fork (leaf 26940786647049) (leaf 57727112224777)) (.fork (leaf 57727649128457) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 101716168335525) (leaf 101716705222823))) (.fork (leaf 101716705222793) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 90067113590792198824411146)) (.fork (leaf 102815948431523) (leaf 102816082649251))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (leaf 103915728511147) (.fork (leaf 103915460059301) (leaf 103915460059277)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 1433647) (leaf 91277957943850287122169894))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 97318524510375) (leaf 131403519221931))))) (.fork (.fork (.fork (leaf 131403384971431) (.fork (leaf 131403384971407) (leaf 131403384938639))) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))) (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 35737416622097) (leaf 62126769446959))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 97318524526737) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 132503030849681) (.fork (leaf 132503030833321) (leaf 132503030800529))) (.fork (leaf 7084346957107568115856) (.fork (leaf 1466419) (leaf 63225475784739))))) (.fork (.fork (.fork (leaf 63225475784723) (.fork (leaf 133602945179827) (leaf 133603213631667))) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883)))) (.fork (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103916265447589) (.fork (leaf 103915996881045) (leaf 9002839869819446395028))) (.fork (leaf 1499191) (.fork (leaf 101717107859607) (leaf 7010591510958326464662)))) (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614182553))) (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 105016045559963)))) (.fork (.fork (leaf 103916399583387) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (leaf 35738221977629) (.fork (leaf 103916399665325) (leaf 139100906021045))))) (.fork (.fork (.fork (leaf 139100906021037) (.fork (leaf 1564735) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216607263)))) (.fork (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788)) (.fork (leaf 70) (leaf 198))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 15503777927)))) (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 48933166964805))) (.fork (leaf 48933703852103) (.fork (leaf 57730333745223) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 59928820162635)))) (.fork (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (leaf 59928551710733) (.fork (leaf 114912724082885) (leaf 121510062301387))))) (.fork (.fork (.fork (leaf 114912724082829) (.fork (leaf 130305886871749) (leaf 130306960629963))) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192721)) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 1728595) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)))) (.fork (.fork (leaf 121510599237829) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002018649834291348) (leaf 1761367))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232775721031) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (leaf 122609976631495) (.fork (leaf 122609976533143) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 103971162662587912732344344) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187708924056) (leaf 1794139))))) (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (leaf 53332555816989) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (.fork (leaf 51132995575837) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 139103322218709))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612375) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025212121) (leaf 9445746397716005191888)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 1859683))) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (leaf 57731139018789) (.fork (leaf 59930162274341) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 130307766132963) (.fork (leaf 130307497681093) (leaf 9003074085041039229124))) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 135805324288199))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (leaf 66528037642341) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744))) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 9150634525732254580904) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 139104127639781))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 8855504637150434525356))) (.fork (leaf 1957999) (.fork (leaf 62129856929895) (leaf 69826572574827)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438291503))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735787) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 1974385) (leaf 62129856913489)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (leaf 132507057856721) (.fork (leaf 9445818464107210014928) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (leaf 8255365235) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16309313747) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260759) (leaf 140204444672243))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775325369))) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827243696235)) (.fork (leaf 140204713140467) (leaf 139105067229403))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 2072701) (.fork (leaf 139104664527037) (leaf 139104127525053))) (.fork (leaf 9445872513900345131228) (.fork (leaf 2089087) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (leaf 140203773386943) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))) (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9408965512754617893054) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (leaf 70926084087873) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3326211))) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (leaf 3178765) (.fork (leaf 3244301) (leaf 3211535)))) (.fork (.fork (leaf 3457297) (.fork (leaf 3358995) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3391773))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490077) (.fork (leaf 3359007) (leaf 3211559))) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3244331)))) (.fork (.fork (leaf 3359023) (.fork (leaf 3391797) (leaf 3424565))) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3375425))))) (.fork (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162443) (.fork (leaf 3244363) (leaf 3178833))) (.fork (leaf 3342673) (.fork (leaf 3391829) (leaf 3490133)))) (.fork (.fork (leaf 3539285) (.fork (leaf 3277145) (leaf 3318163))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845))))) (.fork (.fork (.fork (leaf 3457381) (.fork (leaf 3424615) (leaf 3309929))) (.fork (leaf 3539307) (.fork (leaf 3178861) (leaf 3285391)))) (.fork (.fork (leaf 3342703) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3416479) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3539327) (leaf 67))) (.fork (leaf 195) (.fork (leaf 1138823) (leaf 10201653272))))) (.fork (.fork (.fork (leaf 10604306462) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (leaf 11678048302) (.fork (leaf 17046757502) (leaf 10201686040)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 139647641436176))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86871619387416) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 123155503644696) (.fork (leaf 139648178307096) (leaf 94568603549726)))) (.fork (.fork (leaf 95668115193886) (.fork (leaf 123155906297886) (leaf 136350046027806))) (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 11543371820) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 139649520484396) (leaf 123156980039726))) (.fork (.fork (leaf 136351119769646) (leaf 136351522422836)) (.fork (leaf 136353669906516) (leaf 139653010145376))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.sepC 7 (by decide)),⟨(m.upC 7 0 [6, 5, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩,⟨(m.upC 19 0 [23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩,⟨(m.upC 19 1 [23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),⟨(m.upC 61 1 [57, 53, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 2 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨(m.bitC 39 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 50 2 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨(m.bitC 52 5 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464570884,43759538181,43759800326,81366276542472,81367350284297,81369497767946,151742536912907,310099059052556,362875617185806,327692318838799,362876690927632,362878838411281,433247582588946,433251877556243,59379802542101,332092513292310,464033908625431,340889143185432,393666775060505,464035519238170,85771840229403,94567933251612,367281180872733,376077273894942,376077810765855,499223113076768,499224186818593,57720213539,62015180836,53959954469,62015639590,195732667797545,195734815412266,230921334984747,459649822396460,512426380529709,477244156055598,512428528144431,459649820430384,512430675628081,477242006474802,512426378563635,58794086454,63089053751,55033827384,63089512505,63086891066,239715280654397,178141553659966,204529834561599,169343313154112,239714204815425,459650896138306,486040249208899,459650894303300,521223547293765,521227842523206,486039173369927,521223545458760,21745864778,29798928460,21206896718,32174977212080062009423,208931102888016,490440443531345,477245765029970,490439906529363,490439904563284,490441517404245,486042931925078,490440980271191,490440978436184,34536448719079703908441,244119770468442,525629111111771,543221297156188,512434432610397,525628572143712,244120844341345,525630184984674,521231599505507,525629647851620,525629646016613,516831405510758,31947657319,31410196585,31409672298,31408623723,31946543213,31945494638,33019236463,26576785520,22281818225,66311590002,65772556405,67385397366,66311000183,66310475896,66309427321,60941766778,302267762492004626020765819,266113223659645,266113222611070,257312834621567,257308539654272,556419732115585,547622564827266,547622564302979,547622563254404,556418657849477,556418657325190,556418656276615,538822176313480,538822175264905,279308438048906,266113761120395,266113760596108,279307900129421,560817778692238,547623101763727,547623101239440,547623100190865,560817240772755,560817239724180,543220758712469,543216463745174,279308974526615,560818852565144,556420268134553,556420267085978,560818315169947,560818314645660,560818313597085,552017925607582,552013630640287,3723878398533908715133967536289,295012731564574974149791907,1851340786573205404646491160354512563736741,251482546378130106297258151,311907879299243541086212265,23909610725211147210922,4026765484,10469216429,38390698159,40538181809,44833149107,3490025653,4026896567,11543089337,37853958331,38390829245,41612054719,45907022017,116561923903682,116561923379395,402469848453316,411266478346437,402469311058118,402469310533831,411265404080328,411265403556041,391706724319651455163306186,31289353326164871090379,33650536567599693697228,33650680691583862575309,394124871286943072905269454,33945864629959086248143,472847183614160,481643276636369,468448598134994,481643813507283,508035851194580,516831944216789,503637265715414,516831405248727,25962752060549764190503219527389401,101210296539,37635807919851809476829,2079965361398734984301899256031,111947714784,110876397795,658865096222756303902982649870322852565224,3783414369405650210799482769641,473913975381508598435877098,494455678061052546466844908,2535607095586705494856107430125,295012731600610359648588022,2060145022143449308805405741303,117296390357397353511685126152612004619517305622776,2476152119350389026210031046906,113021456635,116243075324,301056917940763964056211710,24989077512599129068293972283920639,2060145021258005580073207730432,291385511383846930658562306,36750364204313750999300,20771653705709708026163038458679557,228513546299462681098326279,461828554846805749273661705,295010370147117758516138251,278084965896596592349352205,291386101679666085457367311,20203726420095426365493659035701523,113023684885,297423793991242605182685463,308311653576219430940381465,28042366043830084112667,229723062631056051436032284,15416443854579744614076152982016287,478750269027835068952154401,308304126367774272855937315,2198811231504886504404969623844,2535609513438380717716632736037,37783417958417406103847,170161387127468202615645079795671437612,470287788290532664729211182,20771653705709708188292620749050161,67797605706495997883648211980384342325,309522645683402684265074999,1881890119114936044387171766584,27009186215327559356729,3723877189608053071708579172667,170161387157184808187556202357419348291,309522645521242297663721800,111948763465,309522645683343297752043853,309522645665370692764242256,309522645737421677652578642,37634727005355653271891,295012731672674566863458644,3723878399419406515654096589141,2357267556681259363553881133398,1881880445346907620353327534423,302259054529800367040696666,2535609513438380752900200042844,297430878405763610013012317,2535592586705838537843216519519,2357267557714277038278685790562,2535609513438380695724521132388,2436495720376259463441191571813,36749283289814641971561,114094805354,2535609513438380711117683921259,309522645683349892941975916,309521760131528172617109870,302266581756288516842918255,307100217846256132972482929,309522645611314291016175986,3179170265135377921183987667315,24989077542822864908519858592584052,70456386216624323759461067773664432504,111946928506,372358007887384040822149500,43204940494870398008804077117526118782,115170382208,297423351269384840449134979,461828554846790351815905669,3050356800613450062417428124039,37339939401345189417352,30992789678531565930457468298039690,30506011840789780536677421177147788,479948568225676996370370958,301058541254246842370396561,3733781910583041524623105069459,297423793991242607867564437,101210689942,479958604479581744309408152,110873776537,696975387951878086046353748768250269405594,115168022939,3733781910583005487027845075356,23204007592447390939370032240038301,308312981777792938081489312,30506011848043778176258149627236769,3783299521304960605267365433763,114097164708,115168154021,3723877189608053071699988222377,3723878398533908723922275439019,3723878398533908688737902825901,115169989038,25962752021863695313052498836361648,25962752060549764298616000473764275,102821302708,696982703330828645146361929322973008728504,25962752089563983969367094224261563,25962752021863695313034906650448316,162184964378319173067663356096038965693,113021063614,36749337333016075899329,2476177510334501825987165655490,114094019011,309522350517430315079471556,113020539333,110873252294,2535602258997712979467032629703,461828554846790343225610696,249922448552422044946299815446302036428,2812866950717532497528352018893,372366714822651027402133966,116241764815,5397335743342004957008384139956039195459457488,36749283289818937463251,11285516582043980757424372559872755774256452056,305893801864919384413311450,34831632655246777520604,11419359170176441398305943895874974574441796063,111949287904,3733767407458171298338078069217,285340734711801393967174115,2436545287220325404174139560420,84415795448678549124482310457865507302,32470161148251430588904,454574999821002989960434156,10304662526724178028491843487175149,114096771566,2436495720376259463439580762607,20284846164662158320711406885868020,32321614270791040504310,302259497323733320948093431,436437274973455094019985912,470287197922664710911758842,3723878398533872701722326569467,25962752021863695313052498836492796,168167545024829132068875993389689344509,20528116206224969868359256222601726,168832483471951818847277917622836269567]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 34167428894730822765284401692848389189984214963574283318386093558457479894031424602642458005399643533151197187667469514843739342326926436494049242621071147895954073565649442343449072253642798197842275097368900174017032676144818837996282475640152271921399428082032607933629157702888558051395629784363546356133021937040084566763928862191495704915884654271029178395071885109509321984285181962519094550290858506129690363240891636134130444836555288042478977273345509296769855607239755545762789874065828482603157082882592297514709236838765373922051815625081939388066700196273535535986862606388166337238161824443387615071430421819025482255184971767802891885030019595537843696739452474111503341511867946224912320523688899292453891637412286024835874721128384221191398627627054593802767647944858378328017728966359224648047774530951383029120657201088589956160246551397575312316678477430802318246435036438128667771637450310664367363831339434715134298814602084382058875633546705114571323588842092883288614291296813187926588583972789481944811512960830244878532912524542220707016754514087798588507348037505152108169101449304741993992469654373155057061032326592788820735497291454589619400237925457581632524094005450783576147140257020766707064982869980842680938853390098268318658645504745262742148556401293612011425791242761487672203157552527060396822142086384241571628487513387301670722495089212231719217843822028678403866022373813938291426949180611887920932558298615156807829681465574562070920152434333947053011448044074801477917333149400917175977259860989492894171853951032107115990949700499110933992489683324407847676944278292574986327867629296891641126054139810730517700191366438492492236929739045236327574224589634910465025749230384210865526383146686126886114968695527525264083125151753438991362400022081065064518207665713826655555380950210719023603555096934148744282386947866707494079667749116149665071269093285488931253292111951240824620323664204628646462417529024443721433852152848775069295076688060009435424888644291714239231688214057915927464891562087651511801411198048638575228357886198327806838627679298047965020346552621969544629883820144924223961747195597958207071627299195871445404646842261763881692070026221416987670375123859626848961069310724169055213391127033636036854646419863438250328187996604241772140384971741445096775428114517517992250034762800169342791513264925316374876448404502022894669991609707403615556392623427950706382412577986867491219983322677389083780702675462809287461900192460862007894300383766862297097883201450648786747391637631677317620606704011381502831732585280589210438102638468605112660577504101959795221109126918531177617451428923976260783310517311622394953098530524445701502566413052982914272126303194334547682722526390781581800312827350584547826001458262928383095038711239651564325211047105321596069844187231097543145840045211433595910561191388614310703474482357066931714401811702854849343090188055364376755109019236178033652691039008490965755414655923740561305891220208796674417399406831880499049633142420601928144485744497526640830986910563790372800836545818060248111429141307101102743058821443637442734070549389089258671072200935427930698198766760820327360566452579189417486178885378015692911520329662156312327847975659681739315935798809212976215480140697459614720717792690463607553089899566309536862595932979392833300529643604530222591330255660099247165422094111821502189472171621996627452113065130379482540445468126810394641142999560475180720134261607953741693874716257560379285332254120966020309073954922118094127049905142495589736963309764155507711380448241214475220256764044907677070321271119128812110373770325771612068108985138604968725851026432173967780157204285754631541777795751930352568169782016011007318312537149797083721920000874063217238552430310000204724692311455441791225198147375321469502083847507297319473042714328843134740114346200951395872770320279861538329348517994606701435101646774842749252512095967241722688090275166968377546176698073699981317392852938263884003960872749528834380332741659789993445359276079586990741656660332323066093617894107950871245657632116166937500784819971890113482405803986902992971148722481074660661466210548565846124671723381229159114866523497043020904631848027586503897791566359414979831510339877739433652152960002)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [168832483640337054584519188760034152960,168832483640337054583780594019609219585,168166814947235641226789719528629998082,20528264794087942587006130404594179,20690563684998413082566505186857476,20528076587307419161921582972408325,168165516714545337317056836211546919430,168166896017446886957491847531043623431,168167545054554203810945413843084775944,168166003432948654752965766292383863307,11419359170177658412250326820789814814389441037,168166896017428749380812744972075143696,168167545024829135610686959105732907538,30108185147923100733971,32173968282603196322324,33945143970446965805589,34535439789602838221334,31583672463447323906583,36750039967126250623512,360268454363168795297649177,442483380261475680100225562,355439244482743809409618459,272040779628476411782599196,253902021312832249476518429,406215605402765844656951838,406213243949297436000260639,324003336069786156507730464,279289906697023172663087649,297423793973223807016079907,3723878398533908715125376586276,493256788495342665231176229,4278468280955347790035913347622,4090253029095270880087980479016,4169524721794883800937960509994,475112864947218479671546412,484794307758040261008233006,20528116206224969868359260786004527,20528116206224969868359258638520880,20528116206224969868359254880424497,20528116206224969868359262933488178,20528116206224969868359257027908147,20528116206224969868359257564779060,20528116206224969868359265080971829,20528116206224969868359255417295414,20528116206224969868359265349407287,168166327961394953161599057761841975864,30255578934535570723385,34682797512225863111226,4863988760683450941,2505819154092980828404048073280,2505819154092692567241570783811,309522645737428285192540741,37783417951811477475911,1377629194350032194470228489208364166156875,454574852247070182097588813,4169536812676645655879899419214,2416677798529620899475105157712,291385954105665107338072660,3819512132756705879,20528116189297794748375237523804764,308312981777792936201654877,32128386702617090455682827799564894,20527670510329403870444997156672098,2436525944407211570107343934051,2416739461273719729718365950564,168167545024838807607539686497836208744,411048357058066173695496811,297428516934256593191146093,2387020430027524740010880537201,2416730997464582686614689026674,279289906678997778231399028,168165516714548964094515680099071038069,163513705180270131314024230653755331190,61149356139072222536005628373580255865,277153449228916991009307096971806904957,34535493832798366831230,275660470546840765208892035,275660472618516385813926532,37783526057994817868422,26043881727984345999176293940335244,2535588952401153232199535170190,19148892559436573398894741836927631,3050424501049698372588841570961,22717170333585195676965467746669202,1125473186273193690495435806302118689965776031868654230,10304662541231287863867394925826714,168166246940707351270227009863262016158,4107742508908417695,2436553755900015493231129432736,11419370061872342711098973766263964673726878370,17039685887048791119097532441885587752400949925,2436495720228595432264582238886,11285429455799126453804172085604498206677668520,295012731672674566862410409,2228535091959916952035344519852,85080409585200949090504828480282989239,1388516896887678726222996641882120607732411,1350403942564537833399225782042702287704764,11285522023238050920233134172169368889659364030,168162676820606386805929546654898590402,20528244930226177149518081254888134,25962752096817538851017280992875208,2436495720228595419067758449353,10304662541236600580203819610641099,2357267556533577324573147828940,34978918342278345528016,13955308070362652726132898336477905,3060342529211758617482721497811,25962752021863400093072132722430676,290167877673881098922627798,207956493658659112690782935,6277865082452756896170479054715033733865528927714087932634,92450505776194341841351520051041174993493988610780,757352350753694366081623389341003375069094808890249951,2416720116099134423836301365985,285340734711810198651146978,92451130262391455150026290027933120666528034198243,259947093583189105867264741,1377627200507988943878061801879086195675879,20528076587305795812297734905795304,29856964820279730287453196324999917,309522350427382521721098992,309522645377118313494844145,1361292982525234388692270779564035243086580,28272963879487195926407919473231701923999577255294292375151993644157113095,34536448719079704204040,229723062631075845329589001,36602375944750834127630,207960034568794951560598289,461828407020607583086940949,273244834714925284021342998,6277865082452890744199143162645133249586506107586753205023,309522645611314290210870048,4050661917871631396599383659298,3050424501049698372587767829283,18243686561005654557808087485114705637470835496,388084079850297963568534313,309521760167550372834743083,309521759915285021760066349,92450996381699007942638201794148794256052886836021,168166003512181652970508562402626638646,168167545133787202028488209953327551288,455773889440793453876876089,1377628529086789165152052471207883842130746,766340952447862639671529855113111879140255755954164542,3723877189608053051911195857728,2227012519653604516969650643044061765899073,93547390322096707914775497419058845567093646431042,309520579431796873013662532,757358562849276868772005695550030578618030380792812359,24989127097901136677734560738087752,37634781048553328579401,309522645683396074307818314,168162676820606386215471606709607600972,44214974365898902536844484252674918008472383722318,2535609513438380704522493203279,74445287386268799915788224592718533456,2387032521352242679496432882514,766340221161689959226980607214056955059101492548342614,2416735833167915194939288621911,20528215254729396253992505972134744,305891440447455574126203737,2535609513438380717724418380634,297423351251352848142472027,1897366487534094361538634982407985077572839155999200927861117725101129600561714018,2535607094700991517154474824547,6253339160545037457423580427495245445353755828324719268716,6277865082452846115485488563625603643384218127815713100656,3050387024349290319090063020920,2535609513438380717715827430265,20771713134087214659384079620969341,3050387024349290319090063152007,11151712112846314364934975364545932863846323082,37635789863667294770063,43204940494870398008804077116720976787,1393964742453297683978362891198342588928954,766340221518589000669630224717584881789026489464951747,309521760131563356989199301,11419359170177820790388742618663544655587972042,25962742118343085810029934066701260,2476147283499014146966930396109,2416724952687964710671736804302,309521760131563365848552399,2436557382677474330521583981521,2436492093451136568583164466130,2436525943964471686941467710419,691496974361542933617600164196860528726996,11151712112845665337702159587847952043755377621,2535592584787124941598610723799,2535592584787088910602568504280,11285532915597674032673400723617109607083021273,11285451232540975829117007349945782985031029723,297423794045288006176936924,2476149696628070683185024570335,11419359170177415023291561375964568435322917865,309522350517465499452085226,28272963879487196122594288928898694750295692232972802368365828210154181624,186099059372725088610732357153108661241,305893801918969177816830970,51427927425562703857135404968788970236734532822383988398756863]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8845688585279565569972775613874909203801184440079985217746005882458305829860508221289899007304835842713645698321900176937889741456486962256442454565659723007137662844939619461019198658865708500722268513217191319249435732912649489805541582982877419603121885016611977895397599713789507451537593169265324358430609164807032644754066782921150044854175883494827402171074222192292151859576591686382226939044712668379166936992166038568090977163983858130046530360465154654262219499023246866705094024569922074912515540654904076350420290413626113415731224274372487402514661691200712969845693715359660324592480145470507207227608255865196128343371406669803135207196482745310554219252343646665174532598790603836045240296172540573286829434448247229703176878880003622626496222388155698352615907653652326787275018344712290117385573534423873994079961813244766712968246270632800952666628222892348440164989426495393318100377661313272104927801435830609544441980257512380728709053094835882471202640087844353622706974340430849236021093596008190522618407817875429718773178752086691318705457757961856082389230262820455038965961601933900271245116081997772479193620932659381549962929057302740938452682037847042966727359289539412625865687812069355829274064941830207721684770547690036453539650771220348174695383408917257317668088694004679182455182861452868428335192172810087326757485365295121856235542132354759543026354479583995733669211924540608882126951158365108828055169075370422202049373803355000307254897334410144331193953514956896117743464448484875180460978048267363023160667644396358619629308658481567557043212068313628854795921647922717654595959212559763877713558524916417019985269374707718651959557413826200212344066546874372007884629007840046993446472477635877410875639590441479879765466331570578517368252919849697316592035693039780269198385181698888944405298825027986922054559449150117990808212686427834542032113608521836686060359123376637076540548914857116047453337610079265706221575443758079951708008794200019171730579645970565585030533020625822089654360789087611477697819872378335626851782805553626677804164610330537333667274309764157273334729156693050525951566363372567255919036470495783523531867724647990599407098418610866319157390427010338802268200364608378420118319756015253763387734251585961225717296007778564788139725834773681773522294546115206798159928010182754556716035949966175117986430852464131974871289421957281450021363066884683435132221920641626412210160298152755827158748725219315142512071987755125620710525911038345650867085385996973050126432379645826094553785723969314073655882619173472987536499686763925612340636810959777261420713064534795670733641404459892499319117944755133355077004488916888963298182148697483464814345366300492650186688205718256615956806625238833634369337855122908116516837303702713716039279081360560585668156469372189235392309470086887357795291938272179732480072586308463456960900301098529953698910635520718416662143495666980199434406353998230562203372993876793370049016700477307185420698798351695213151877119080699894292824110819448296163830255037486228741682573501121052840152779590035031965550038819809000265210780202220136149030611863889439785764841708092982501546308242335751552865172265440355722640003371882023071757907472867763444043555603468188250480560929669601688256894445092262052912835020902316153993995043867711769382129356162847734397417010798796736624558069951134387841186092851593664584290543884319332903453413359785295117200277459010016270319516422188014349729918655882601934879873144040296313213656812712048667628335673908316078119392592448604001396704036749468557405912905929320468570881196741224170767223699996640107195163442174586347972460982)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [93547390322093380625618934208076910303648764826968,957900702223469437919727327091559855706287470268945758,51428221703620495424549812187300684865940882908452536091415924,20528264760233885116851316771689864,51428221703620496762605415794228703745330797717147394730005967,170161711725229465617020327815843583452,628644614117426700960938529298158144519377569902931497157315401186,2535609513438380704521687897571,51428221706616941609858061079993336425185398861285677742822890,231612120100752525203000919196883803279741640352070359040061229050795364324861,93547390322095378362280953794801383304093989377535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6754892578258077404003570487872396746560682013251165612665772112416809636360620131345390356883863102506074064043003715161956038307928466338748058056024048300414872816813754552482224565324131585361031167339232606241058388747513562870556047562516456573767925442173939281480334879583755893427759596315097742401070633981670027364017258101807440979851078422205467848736537782775624262869500503300364476770899098981528579253310763413569024221978633566920883266842122173582354926178314626102500210181944533199705027272460736662452959714040657357982902253302865085417544049014653430178161317005096839707793691996059160675625523512177212472679843224544629912962269734756314618670739423242360398182424362043851682258763714496284143293277523067435513669945829180036416942403431372819401995485788651581103652811616971616267300668531484000702480585111505220690588869658823613224163435290457644025506000048095061885447639345953469898656070361127461126508886807329675935458314853964456967152101253259218266941938781843685525466186245097696500692018027273869223603925192125536723102441126197613189108256048713123480831267561661303193650272936877075154476882565357208315012898774821906052446559373480195713558972894649239434118204030036129307954378447865415303118263435917176837990631626210790464754655069124690270543041312145509090652776620737541316654705775622453338896673798169190313372793065557052339033924162748045919741407683755586971020682453357245045058823089093809078918621466878911603207177617643458300192006801714665152158519806728947446525198506687447741155740774390835445766001676943328848322071955166235276821566832413304734988475992245734878475606138131570977937484831439877931742231968898865106198474311259095973424724153824299846663486530561338431126651932334698020845220083768928121373609001596919182275175749039883478379969460083134637221488186323389591804620310073193770045997530157961251906175699347389935143112961514554319007053081562051474716322739770368958596121837502324807521797373349669467290435053525622564473730890862311213364237146716450353256904002837562951136522250860218831721737204073646507673818104687243088803482266244590618713057507908010002271451629925511082996319489559836124847432242016253848625145289006559346142495169710301654881002221237785287577786596270861935665092744069964240534256254842493335757833222157819798411432894466112017613272398741462235227782654997970463600603101107879274859933813659875377792413746915904193851080642207549088904461252004205064863789898188746130785639226628865189735190039936339008784914973037702279156022711281252646901001209962874776551011949971942886498147922289539705201430583494441782607260098776385607952917431912521707955375629281760727399868804517710643269203268134153006525674490070137729133838944)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93547390322078759117665300133474968425985681036944,6277859094680236257879615745520064446685272700084699436693,20203657036208629072258328350299803,238184952586128548187150071,766340221518322190715400000676276779671195432118032301,20528145930086162768583039319938991,421300394028676834549542489350418994386027200189987673307693881283,51428221703610265046903858753147628418585984593793273652221951]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 249454571141888522994115796714532868540312234235814916269745770877680771310446646140902699814292464531663925466405347585021929654013321694616616263627762915413346393879580762822992992767962761654243337160396223730699690907044463946143202822126203190951435375113473985102411639745159828184621893515058178250769652820194218816229498798785453626278835238288789066371242030629252074418894203895552397035714735888607175349952242009832047222404304163085076885250459854589220554587222442965750846724293915942092171901046457213622040065172535537475461368659238014040090426199718985675560884444616454047017934434171877187945056983263763491526336902082498320239315825600612117957877071901484870051713575493852535683236602138664408525436470548212486813684736361230540569613550263752686647257269953771992369241376700147966557462064716585650130058474373063218553824094890636489985072029269270766102406744598444669895182812594436326213801532626926548923965763191297888023231727491863227084106950835174214468883697328665689847157949561510043109544771599773196093212687274489384616582890076455113837032558701371263918154618073120672067126221110628834197865510354590973878153872755429144823445306447557602128770225025585044403921505491925711525557882533338546053410103774890272618768227154181798798085495746470373223428354213465282149797517067482745247745220302812601702502736765782116952443295996814300373473595667824071631218784136074203684190609249946396833372184965135873398096763180620565956897356968270250322028906955280224369468284711877791361386165060087408207664933290111020841968663220141352142563237911609138061108675651243141450336764974513210985429186129913130787765146003067063983971450382834142307207038366523539942464449617170497025696704892043005911992346667269649974720731949182226489701494832391341061733415135082812387158089987499845427321383791446584447675583500913260091186601654357076166578485761157223221986228761087943967434611079190034812509753133712521829825115495283181201404434761639962952720214334309990504483798851512321119554508940654511335798867915794783768745081758763924013620458062560210540899734067213273121372273464894629253656301633552969315376149548933691741078387814116865331463414102103074324991670751878590107011324585746379993297901859224743596832501525875017377393621405019923897660919074805972309276116548274238642035908083354101883943602127721083633693495702197963587128346376418510260434112086313846331392262058557781010979147145132506260857660789156562218373318400102663160450324703695799313355730999499801947302549446705326113962663961856352369269594450237815970350395584296045117398389488787771702659209421985193896524281611494332598427473629927763152676611404983912220795633124537236420657420567237347925902575034414840135679170055108)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11419359170173439245155453692023039712404871213,2535573241236087292592080787504,1393946130908349612467946705881550094342193,302259497323715728765458483,272040631477986096472168503,2476106174708268757174098663480,302267762492004611255801914,92450238129113081796825543367057956940105915963453,3723878398533872664338930374722,34978125583382422362180,223678285760603619496564812,2060175245436675758910058469455,243021246520722781740603473,27585225980556892053241351174395993,3882326258719940343936451811419,93547390278526606107402407164702836460878413830245,309522350157142350796527728,11062509097488693951017125307846814380531062900,33945143977044304173174,1393966072005802115405275577954105344530565,270824768637645866464057495,4017553956854798699,93547479546819679901746104449582959760787966433666,2505892904176652344478271347075,4594082886394812805,20528106317213683882076276409112967,37783417958408547637640,169497097648128196393367318282787756426,2505877188731221041086792604043,20528185551422598131918098386000270,1377626535894040619802779403135725832903056,295004614078322860752017809,1377627200102301137723771261220349281704338,297430878387744801109088659,272040041236183747312163220,309522645611327484350405013,309522645611279105838258582,259946208121428378947197337,279289021235282238562310554,291384329711228145885452701,454574999820965605759785374,305891440501511969968036255,2535609513437822187798076266912,3050430545678742395942117087649,11285266100322637266107083300532726614002637220,3783298311641415384663353432485,10385792185693475230774514389129638,11285489324890561114859266738888904787004627369,34156845569442210263649387090319786,19960169089388443691848181800868267,84415876746671973370733302711711668652,169496691514600756586147933799960254893,766340952447846300802060431453545325504562254298093998,85080409288071160260177547784528468399,2080039781052617337283866620197561972005296,305890702577699229794441649,658865096222756300276205136945853451868595,15416443847322498311695915800861109,51026487165599080905914482789651631401843862698146475400763849,51026487012947061496068606191424319499337116229458980162509280,51026487012947061496041377620463533751724011512036878438898164,27941127278838754567453363103063559589257338590001012038619043886961465855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 193463690082564125367687643691768812518185959465096127966829728572655492487985737627097600996204013667607982669370116374138318336058652674591821901120881322027774911255372258414212132512140261382808894687728456668205181311184277996163216575427641827814598095584755787163875283613848789625614291617483312880277304944155175143702449848768656744682002542130955719504532735422788394015610654689453836053496459899836083616520825587848047570426312909739792678802918969500088034705580755863948295973648769680190121521459645840580256249316965480256574056406142556850626216899642484407085867739590319932659407951984855200863353825578991035708334264857754035010355622227763622232030630676104922550293694365976223014684160581462469675669358257519262043309832130328601388388191154552917946521656639925468829255952164929250710407819405505645192205230449383398364514192754244308753349808269689747429118629295311990033525317016014245404074897434421130899183107403910535944628932214020942591390479615698508101368054275874350015621562294639112257970311851462312533488521272545934040353825581333540611450117662200620850443543032990058403340576928049159826031644996286193650200707247732264896888634863361863297122287762697207586928035465341709050061072835192572987340450306786161844721099766466551685881960833215728735634907626739375842324929651664547536139515796528672132315742264819909388843800217017430824015762084681979790647908956828569482450609680907928796291368629502647111924775953664863281493034746088511619322498333060162875788154338205293175134649748024398081118295509977889164110547162128270512429508325746608888242197793030925081296537143057128250380406975954143774759239454448265533785272867021238006127467280796501573624846734047294820952535054923229599662543562893679781089166347169200109860973070947345166388085422974811345690483436747583217948211034959765200609952392223958907522319980665332914313252890612886145730739358003235301311960813776849472119608045176326047278142123768883794769463553008623963486084521425353896692709903212724001310344483070372453716790184622403158159818927083163352940839285673681891603155940299759428802878810834780094072466432734341139585176713505672962742548752747978992193255370974960292376526984597886296748747096041030870117808577734574020150286121030273279788089975461257394385275095621410776533475935651749743251306124031291228288871093381447732576058353590873246922145206872049586474974655575751042671006372799328217074013024737834726291231909233304434670259728626730489939726819941328722106780477130885242083048494713399471939046000991861949168127483501001402676267573483740978642260280272885847737791873072181693239362342577957081561285841681803993463898708444771491709519772797698581011895631477453442641108125932915390283514625524118374855374963791276799620954222688883632933268308267897621277276140751463617073699970646353196606270496125147971841661579119333338275444928590956954874874937037718542523786149288107343777251081500003106204245848834525144652688688238269179478376817256535394627092178242421596656892653678014452407948777935116176744)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [85077488393296385530404268844738583078,1677068371670753600593998911891938563758637,2387032521352242677289356565040,3451289534462810339762250315231493860651267945762499161538653961755199,2535607094701207700931704887875,18256199077747703981734733983947370,2535609513881102575485661977222,290167582453918325531875978,2228535090779487476296339364491,309522350535468912777796236,168832483640337055027241046529063393933,93547390191390391394380528719874845272361828883086,20528116209853075492776459961244312,308311653576219420471171738,309522645611292308568742556,25962752096817538851017276697385630,163512407106055497606972960848680131231,2535609513438380717723344640673,2535607095586705494853691021986,2535609513881156653874959260325,225993748123297664182642430146966756011,3050424501049698372592063322801,1339504275514120314093336072836346551311027,309522350535468914121022133,11419370061871612415567581749688246393061644985,20528185553838826457668869489564351,3723878398533872686337485445848,309522645737417289002293977,3050356800613450073412544404186,261213828842246279537696476345648945887,271847652808525606520926932827891702496,1224313086392039561331784083285166439561718988728900321,92448409261059952365595073178464276351376248937186,757337368666684805523276354614055583485566223336545007,19392311138087768353205249578048248,10385792145795971596338167433435900,297423351251339651318586111,1257883702847407272653900192512,2416724952245188803124070226692,249919852403992777532035183638330776327,64484593133616102288042636433559359687588863137181239720745745,10385792160306032874743317551553299,309522645683327902709422874,25962128096456822802567497016449821,309522645737393088470424350,22067737062483081221959263700818720,1829538788661862255573679467768619638987554,2535607091896906265157354625827,757358562849276868771924496578510848459830435956267812,2535609509748563508813944888102,25962752079892577376412467714366248,31436620943808122166058,92448409261111799235480915304874756091808574741301,37635645818847963880246,11285462128887958142927045947415622163497360183,11285489356130826757760082502198935902922087241,3783299521305122723869572930379,696978715322124621602447176788692339137356,757337368666684807516874890010438123880386410840202061,302259054529800367040469843,1350403942564537838235371818403174439131992,162183666145628870042725544627421125466,37783526016212301486954,35126762546024131369839,31731696813386354170736,37340155633507915406193,309522645737428272843037554,309522645052762382226627443,287751354254497071139167092,272037974534283957713116021,305891440447448977056439158,372358007833314454061357943,259946208121448173377919864,308303093242002159461669753,11285505685695538020968214933501324335636683642,3169280050826692272139925953403,3179184781248035068031240805244,10304672454427731124352693495110525,26043881727983312981501561618963326,11285467573406315685512524459491599642657168268,84415389889574636852173257515528231821,75533640975535298717489138052574816691214343359623811953793934,1377612575754414015906921951049917094304656,9817854989305323991041999526206356,10385792168765562006875540051237782,6204107724117481899616778166535803487085434122368012458904,7552895362755766978797451024686753439581208240243347757978,84572667474492119017412674821993856330401735199652021652364187,11285451223234919376575906768660760427769502622,1388516899564976605781791740288030194047910,22717259503954093552173531802114985,80427868191265308566957683848541903788,85080896313489654871773947971519683505,3723878398533872721526152502195,20528145916785912717485862659955636,168832483640337055026502451788638460854,259947093583189105867463607,33797804220431612353465,290167877674017455007472571,1881894954818214500703236725716,170161711130979562758817005862936517597,92450862571781305046051817546844700629584380828639,37634672962157171809249,757356370284844574512271533078692042992473763782990820,1263279692931679371526087973231215791348711,1388520224339173800473138811503796001577960,15360626719450226902472432032848996845876973669278958962551135469587807629322328611826,64283750589575058661021262181800738931340499104093276086377460,93547479546858231732800866617874372220027997133813,302259497323733291151236086,2535609513290716609567498673143,93547479546858231732840480699131504388824769108984,51428221524011809064959543226141318143065740416804817996618747,3451289535065412106357544033053573787455972157167257108911234917243903]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2777047563335508397302086468267515913054069807604502400162933720781311299067469748760827539508559909743606752468194756754583579727658900678385439904324629544465607535751067804460611204740602654165904454461957164625725838051053542918894468871484938925908633092093250937418515142256796242066337658037032680152602613768046227631387237385732393618382672412694701896817385727785806464935582193309280609577530808222095203863323529192332082373814638839353534473539603869674392966264160903764615226615829126299979553426777793433021525812297123833761732057661561653330800924156999384808024295586792327255472833985605329903255426333171752220781491441413748315776185940208996689266001911819804879392258425827054553830903756165524279877135732465280099640732927055617859233199176943219823006885689711198975586768210580006706685960017554364801901851614779145889466308595232702286416122071073408149165321050017515223468289285257479992848902103634694190595696233402478373912735837324602275002770116751816729749165154604834468837718480029891213532759074818792697889259528342336526842861352810886705932794142727738187791565013349502754340838000266907378542762700309721603837438867998368019231900329355880518171613643469057692654835047687174369304854722082881013133899531011363191193299223129793272643887506046157316617876101519413899029842708799177825362566800124861082027574421174604347724702603038847096370581728982445989294700026441218921248581824747831878660068211767206752528120531039408467230745808102311793933578559344922186197826324382808418790205164651936699635280286120316575372530061190976366629086891231337631467247995981855012177197890746988500832287997391535109106285885830487680752598563272038271798595681931809411694302702593919879482333852224229899798244005368960895906213783328386255959026942245765036963332339118326421646901979005123981859320069128436775829139384384538409489610606596970287381209062141893744970198869002904548967347203891038335366994599427990562535594590769818707948016240163496473781819924948345125450877184634624184893896732187470656354237581757784752115071450478332185281973639198698550685351437010844189641277627486332536979855982295976289360364700116064344578888186326796132723307836190551096959922442463580492794247520310072132665967682584454213989583161797700734577287207982656331825957229899045112248696374764047389142464858997460766839965646904622781274325380931214448003325873737872740857781016596611129007247824013552084346490732051160708726295360655706500002017051831131188452779794849905029856063637672789239634713998814671365428930312120831791124532152803816765158106571659835593356427292160385727149698785929381177258120320109400090921484229616265979846093188991880873989657229375151371659158744395259271123595753587941733072304512241765805271432044277867768034991267553990276204546426774015083181687915368946401717542196991420127445451097210774226821816884803621498380783247543141137224961953625708444201834456022202959253848857947233622774956022684630228977441219413868524453276525933025234663101271776507084882287798263935283780804076974329124000245784853536897863770778198041713858869300379167234334720048508271619718368252517002906225352187726591065933132700927069230744126000058764111310366083567638994376683153794451722102950701668485184639003084169722418277750447073657386722643363746503060804369096454227529057575428908179739100956605355872470561850949415123120064646768662389081495008105585451206405004397466222546094950296619101220248890245308)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1897366487312847508195785662288247442091943340434263479093350480690413021801749512,1350403942564537838235371818387785034734601,148887491024146616430709257248028138574,3451289531248125045706379778077604696877804620783330732620545904254098,50825497310436226123505077146911442804504467693308765606288552,18700263310809465775448216954393128238828245659428212737313470650092113661339806506165,61873318811695245365071853959415785550488886125353936846855364,93182014831085578758680783538231022282168623045833,766340218842205540313713896660462438234753241780755659,207956492793932798521285836,2357267558304716979222925647060,11419370061871612455185290079643367831860813197,93547479546852249233105680926739658108652697820615,766340952447813625717845127067095099271214278030794201,2535592585820268668738229018082,10973240797101630572086985925557503430237101539,766340952447813625715735726755335940600810370491620861,6277850112290905847350081788224434994046341460734910471679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 915360162725732656747439304525690762255776530172971902719253576295626439298510124432109480737727400872903083890781249010091344889100250474825046449363797954091173897876674386247930624595240722334588211917127339714198244867735661641974063395560223917529290287587017753351446522052679659579381960651787740503091114687607627893347930951816096265398021547249629511507166190220849473581921692144610975108572393456734049631230373028615077000183556680249985150410374454865539252520526230679986982198284606770958263242955563801402137262745941743905378186754187157760768976942522642298935485488455609298412721805609921756686339011824581760732311210625103468865640723043886107205501395753252988407397988099372605110097499919376834658535802213264087201368006805862046342954934523318899443858175040613231593523938000576400672053169576168861273911853644040575435264013772023677614314762906214308477096954473539957055524740613998166862487738255795069672934169435402025675849420490920680776726768948567448274871740931409652368312731323263090490493006490720916543592569969143662000631090656909743988680806265936735553713778586054633375398610230746414195032796369968224537085535101752948280918607021012537239381094729506425528766330090739585438001515612553260917235914131016023138005012254638088328752609184156116879757240044951978109309213197169943681215141701002556710796960587045883794910506523833924381235361174460893258154372002533966172312146717831713289071991470230900550646757839060833044282463722140247156924428085153389438911907128386635075264114369014229589020808027318698670553825117216585839744828407699023953409560124342784899818080512096222955296761147536830782672977758469936269449962906329643294214216683799480589531435935157596441563792524211572997904514476521214461080116129384348851232522846558564780917480305798160239263098559394161982314771507088603384708202078295936929898123497300924424670134075904197975863591855055218398444806330524801445477983706748446563754339986871073064326438611759535033824361341777777430780499601556702885906638633165140434376878276098814702722670874030925598703605174508711280556523839995056437264026877183432637630158717739548396400607558983728206087263939723342309994980070430409122584263606358286021864507393681256808076340607516175890927738686559962881827207555165562202014412596418174182992329080171919411940753517366743889350268349929385366099381001588714065021500101284524133478296932503952846061260518272784716210520937495582071715696052041634566492597451054361051403080818577283292023337070666225654650075569214092741592930206247029262089778659240511041291187044337414892751407539214913694431945594528533910365459848794956932922482129556490972698055815078671678712493023334288459981320268845017199289398389549186015547093259790868149583311603334041069320104047979030562665599225655170168436851977382456)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522645521136743473454621,51026487165616984345584168442307460681913692630357130886913567,279289906697023172663287331,3723878399419406447471489752612,20528116214689959362855694071373365,6277865082452489200085235590639650363450499401361547763369,10973268019690984247164062995526097971694018223,2505867516734332337680407633587,766340221563103369476163740259600207187594521439772342,35340392588395568923675600719089102395014197152559017746359501603000459127,421300394028604981646814481290536921938380748753780620509202784191,309522645232976737139924929,51428270755450060776421141971700024339400035433220910244405194,11374757640563908714490242228981821998240243701,1897368297558268533460957574958478738911648373742593842613571237427227443172646911]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16120400271314046486064045408838378712629641875514614095554636609258760079889095180756727381260540407614553897064885319213056663876454520858836269360317797906562083976488844896509160938092444043419691813388202711913121008157297982872764385595306679676568620868415640350398838158782629441852331270910325718828962534068438832598108356016477027183252032085252013247137363284850559623557957171186793271733047926108890315885923845539835088211834219379803191526750709623263547530558387115528977643375627765857818205996792672164918625008940823294221107415830333134961831371094615859457816448078885375637609345318521386569291438262523050299399526602443884179720962582061725406380478109361596682116390376883275196715981857560515932894335793014549890071636069848909139577311893939038642867092454478783834121770878232870617524265851571224066758487860052113632967246240743823726051628564376019483134221232749121875592764981118742675869008269703824431295906017978376514954734940597973681253704639500487838209118597081557655397301635264359112815079188058408062907960215056135174846725009152487133752033020224799479692522759560476243956545585151127594535519985775458680538636017431637108965219818345496830447920319259121378646877622516653575650273761233037174271911209041463308580835814355229543484254099617995903994536337076061131771060944295754355603773401711123787832625858970903252054970771015117912278418323053317550873372709979749657401708848296586390542448099701168752571337375891489671067827005226162622307751317821835981063482479131811546115035634030437351276644257902288652968472960552886778052352434385810973335209994898030819612529652266757895553351322645131480231563067877283995152615055532610349742338771860856144435979044448767656846729706584819276407050356363526304310245305391219950301969656229482488520247402501661989365511061590213599648704169660892434459975834153293708087540508979423318487326521844775866755089406771462616924090937710609140106999673620339928697839993733779844370209624341015658858096202909161225755740024937511549506909125529376177765527378822812881552371249095371291506126167480928202080934292101705682780168709047131356694245763078838278962893729822894224420467395593096969582895195917008995489341880710753903938915982446152580355400540134301386091443067252742529044542391816407053767633484376313824189340726118000431426746400108791898859214708892798968953288572634576045580918387827988183158033633497127003246174042711830008048822991346039003397578999384254094799408945675839132320811544178484805176183193918697023368356121377401642158328945822708988169360738337570946062518548788721756005295631795779687164920799027864597656603591970506972001563931185409749690305257378343636096483938429947310928506830328142360450072018895897310835348918847480005696391227639384580516953710752503880644092139617886010391672508941767941665492645778057765269203642859283884)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [766340952447726488838842635760623892453282751471067189,93547389995386418495326403400935356229828276559927,10304662507381364878620179015966790,6277859085909085562355139377715074530647238548861798490545,75733233194790825820477318740873764137622703100772282451010000,41524357311826494555508341401966065892157178107079070673802839818670744038,757359658797316708010637139799693366908666416805061100,526612886564417700718516951719468897031389239460412520816131875322,228897469946252347638879744852370950630014308758697833964460134452199607902719]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1538858623066356210002994523277212242410412045884429395543268582307401371722843663691821025875975218878786126303526902572885918047562003194194185669802808392767401554767284456790861916238586579101175462657327915328401673679175888262006353198387014035868071717984271708226663873920373940713814437539295898271657348078762448573415684599660182587086131045362724969157090844979724125035952803024462620758428995497681957130386954129035694644347395662042736213170678225664031885788579604030652220674309341598982785010725299796473433973717287517837648689564542995238505787527683008428875906894468785899605394856020691434021391053076543047209862100438473224283293055594195182067576706240029327831941522750900048498014487471823908047930270525405247855798621630907775262462156688709081118463734418065657894794911671095434396037449456574412349361278514017995683187767511804290813467215634285685371193236618094356406890488075426887339405794082730134978039845292957362711548239824943171207928035064970804875028002239577173626812130588205070034984530669493173719798993714371183893611332094645710135672654482039141512847938442067973545902918036776073379125008558411100920508174604060389215502472823996433072213455195236480676541839711019382295347451537915923025496532167524722252561440602178723877979035414043163700077136128370463309693812702412700732495212167580718584160227166179452167949777644410082295272570009460902914328552238435247958145098852241650331522872487643243495006976540576909627105917191574030119243210238184080360012972946576000228084221970341564561528684207367812363599520705500312142267339683346268496109439063107580269779883735518229299713080952503970669400916019138741341800840173376080874419380132322042622553893796372433343815512164008587142270075725665801403701524277404000331582485065447229443885157176750757498552976370707271633392088416602081111155173551764307020252427606335987725745703229060508098396833758864261127887697717201346422365064896819879163928516261183014578891939130131160049215415830166084824867280670295808388412876084497457669698335560189926877728228164620774928801411822824448687617660716077171912399092984845346113285898366910591459791865488296281753350646689687260769109467142239146232884496948646320833621389514800415094580239324824739345300977601846673069710380751443044415544692027341937144990075815702377203474373814792410233567167440666214442727568259239084698921455041053188948443514034306852281903370999564919502264763917369373906251960726867619020832905775708750097201554689273345516739720072117185792108802493267447307326098639419498878618251484281800219623543275331118473364463753246367208716996166173703699837481760236339654935824097830740920628575443916832027982009992884703284124064834781037282399385688624370081451947238453446213926868)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93547390191392385398673106677479714668104362402536,6277865082450303531049812686195361189870302691042570183412,766340952447813601124774396007270516352785284133200655,421300193161394354276346255233049190845432927984752186999440319337,1030863554820027705501567516579885676554078937300954980938254035086952604316536691067611685800,573444107652863965691920394766047835041345610100732706475665000102353034406957216254444439616651731870719]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2166207787077574778241762685520680982159038083241929023320761297327164460058511631604293646192890587302107304308148945881682050527955136156523537712994490398497876917090806006673380742080209303220957869932843750126097139776781680827227547119495903724678718038581751790167908734211059724040534470460057815058419126690403171249057691669460240888132679382591969295461056097098579652802283637711731762902082693388565955739295379548064342766304316770246382150406432999920781345841425684937995269972936249237688087152186945690883594202570260523478065481729101672118651759020315735323793361513302352108172071589757671456758589176461385986412220088499634401618212934299902354813822478849223514655119179310206632305445483809492954271210505990491140054239960286231304003053241991361389916197937412429635778901332453170589793949738414135284526398449069897911248262248917125345462115166890550256455506144147455543669014133819215213903576249752610407358546916433926915389420855806682176955226961112121275577428783905774269635424638321693563198896145614776938311051949529826375243745532027232901894203950033470899438121172516493898635618773325377078463314447897446719957229662190277107359012748650242340014407845110032028061082167381554661103399621897667698480505008590031577467497187716516543353656478057448416802310427326825661718451991234175736410805921251591063592268645209297377497634266442821277865454562352963372179064240554077169621660678352734848183285972617208252466827994977454285861585507503236856688072742137554192954962863754750520978437584778064412186748280772123008739814611897724052539344320977908507633127356982712159905826619139148099815980659064994215947755725304547682505082894819128315110737714198403935923530849642215427704977100278392157249581846919116019943780404809867953766145096356951008369729866988818215165835589330967496110982527499754135086363298000825490088121979208605599608784535108332542125647670817112937600078385916640195185699742667629667895813599056129487694858853454844069376578452090491805998918322185748238174870210305228857835983452039293598172217961220042684033412820827884543505030404261207485404170272101390309580816062167861989585616448210845656009335027920330990421106013507820209077702442612455799242561797781912171281036538011083436645833318405509270940937011648902677963775040370907322290958948766318242741950133199091581647708922485585552096807692202331833656690321811674110067831333461493266335503872669028073364220077408770942237871823668535789391727986955817501024234333900159003452682882859506241900158530564967208429793640385113627711698853679113387488191563424293276936274393946135384736107182399039409856688315257381279848036233260761223798452225675120871463621538712564329284489595556)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1393964737828393305243924215849466777740354]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 67 s10 9216 (Replay.Compact.unpack 67 9216 14193820688105043219907508533761094213224073549825134914684029692269175942734870396824794949483618351112823268497915791462656794677964010630181941312935793670877623530294615053020738281204249510960154940396454616102702124913589261208697801004938207262094382130319485021741090560095229657532244105006162702500313648651609039681574975681726086252594364)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 130266100391980719858787516980733016931313912478034431613558741599009917370368 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 9282
  rw [show get s11 9282 = 130266100391980719858787516980733016931313912478034431613558741599009917370368 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have bit8 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (130266100391980719858787516980733016931313912478034431613558741599009917370368 : Nat).testBit i → i=29 ∨ i=44 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=253 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (130266100391980719858787516980733016931313912478034431613558741599009917370368 : Nat) < 2^k := lt_of_lt_of_le (show (130266100391980719858787516980733016931313912478034431613558741599009917370368 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (130266100391980719858787516980733016931313912478034431613558741599009917370368 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=253 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
