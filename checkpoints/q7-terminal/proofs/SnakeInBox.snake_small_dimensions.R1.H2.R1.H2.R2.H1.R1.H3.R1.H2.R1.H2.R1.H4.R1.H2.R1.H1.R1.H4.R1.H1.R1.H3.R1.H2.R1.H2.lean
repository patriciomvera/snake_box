import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (leaf 1171471))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 97316511015049) (leaf 114908697059465)))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 114908697043081)) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 12645793161219))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 28038955950083)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 46732801122323) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801122309))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892))) (.fork (.fork (leaf 7822230220957885309060) (leaf 1237015)) (.fork (leaf 84023517546404981246148614) (leaf 87421443301523))))) (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))) (.fork (.fork (.fork (leaf 1253401) (leaf 48929945329673)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 101715094462613)) (.fork (leaf 101715631349911) (leaf 101715094462601))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 101715094446217) (leaf 101715631349897))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 1269787)) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 102815008776339) (leaf 120407194820755))))) (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 1302559) (leaf 52229017165851)))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 122606352326799) (leaf 122608365609119))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 105014031999119)) (.fork (leaf 122606218043535) (leaf 122608365592727)))) (.fork (.fork (.fork (leaf 122608365592719) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 35736342749201))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 1335331)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125905692565667))))) (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876))) (.fork (.fork (leaf 1368103) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005875314855))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 101716705222823)) (.fork (leaf 101716168335497) (leaf 128105521160359))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563)))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129205167055019))) (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 59926672416811) (leaf 59926403964965))) (.fork (.fork (leaf 33538393350181) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 97318390292645) (leaf 103915728511147))) (.fork (.fork (leaf 103915460059301) (leaf 103915460059277)) (.fork (leaf 130304812884139) (leaf 103915728511141)))) (.fork (.fork (.fork (leaf 103915460010125) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 61026184060971))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 96218744414351)))) (.fork (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 26941189333009)) (.fork (leaf 35737416622097) (leaf 35737416605737))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225475784723) (.fork (leaf 63225878437923) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427)))) (.fork (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447589) (leaf 103916265447573))) (.fork (.fork (leaf 101716973625493) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (.fork (leaf 1499191) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 9150449853405299277976))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 103916399583387) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (leaf 35738222026797))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311931) (.fork (leaf 33539064504365) (leaf 68723570860085))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311925) (leaf 68723839311917)))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 139100906021037))) (.fork (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)) (.fork (leaf 9298023808193998979228) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 105015911309487)))) (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57730333745223) (leaf 48933166964745))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))))) (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 51132727140427) (leaf 59928551710789)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 114912724082829))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 130305886871693))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 8265082710607389065360) (leaf 1728595))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 121510599237843)) (.fork (leaf 121510599237829) (leaf 9003002018649834406084)))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 122610110881991) (leaf 119311441649815))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784))) (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 138003676356811)) (.fork (leaf 122610245001371) (leaf 120410684874907)))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749))))) (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 139103053766869)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371954918370892693662) (leaf 53332690018337)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184)))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 125909316706469)) (.fork (leaf 134705812644005) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 61029808136231))) (.fork (.fork (leaf 128108608643271) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500754985) (leaf 66527500738601)))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 9150634525732254580904) (leaf 61030211084363)))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 130307900334283) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))))) (.fork (.fork (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826438324271) (leaf 69826438291503))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192090855) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (leaf 141303419347153))))) (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 141303419314353)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269)))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260759) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440295513) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956283609)))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 9187586568371679461560) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195)))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852675792886373586534460) (leaf 9335178535360133824700))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 141304358887647) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841345)) (.fork (leaf 70927023808609) (leaf 70927023808577))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304359002353) (leaf 141304358969585)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178761) (leaf 3227913))) (.fork (.fork (leaf 3178773) (leaf 3277077)) (.fork (leaf 3326231) (leaf 3408153))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (leaf 3342667))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))))) (.fork (.fork (.fork (.fork (leaf 3178845) (leaf 3293535)) (.fork (leaf 3318163) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297)))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3309935)) (.fork (leaf 3482023) (leaf 3252619))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))))) (.fork (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 10201653272)) (.fork (leaf 10469212167) (leaf 10470088732))) (.fork (.fork (leaf 10604306462) (leaf 11678048302)) (.fork (leaf 12482723847) (leaf 12483354682))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105999) (.fork (leaf 14228185172) (leaf 15033491552))) (.fork (.fork (leaf 16107044871) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046757502) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500))) (.fork (.fork (leaf 11678081070) (leaf 12483387450)) (.fork (leaf 14228217940) (leaf 15033171979))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 16644137080)) (.fork (leaf 16912572540) (leaf 17046790270))) (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 85772107743256))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 102264782405656) (leaf 116558433779736))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 86871887822876) (leaf 94568469331996)) (.fork (leaf 95667980976156) (leaf 102265050841116)))) (.fork (.fork (.fork (leaf 10469629980) (leaf 13892812828)) (.fork (leaf 116558702215196) (leaf 123155772080156))) (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 136349911810076) (leaf 138548935098396))))) (.fork (.fork (.fork (.fork (leaf 139648446742556) (leaf 95668115193886)) (.fork (leaf 102265185058846) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 116559775957036)))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 116559910174766) (leaf 123156980039726))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356003328046) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 12482895930)) (.fork (leaf 116560715481146) (leaf 123157785346106)))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 15033172047)) (.fork (leaf 16912449615) (leaf 17046683727))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.upC 11 1 [15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 6, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)),⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 63, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,46182978195467,81369497767948,310099059052557,327691245096974,362875617185807,433244361363472,327692318838801,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,50583172648984,59379265671193,112155823804442,332092513292315,340888606314524,464033908625437,340889143185438,464034445496351,393666775060512,464035519238177,94567933251618,367281180872739,376077273894948,499222576205861,376077810765862,499223113076775,499224186818600,57720213546,62015180843,62015639596,62013018157,230917039886383,230921334984752,195732665831473,459649822396466,477242008440883,512426380529716,442056560644149,477244156055606,459649820430391,512430675628088,477242006474809,512426378563642,28725579835,398961164933269543421546557,58794086462,63089053759,55033827392,63089512513,63086891074,34536232497912903700548,204530908565573,239714206650438,239718501879879,459650896138312,486040249208905,459650894303306,521223547293771,450852653797452,521227842523213,521223545458766,25503961168,29798928466,21206896724,32174977212080062009429,208931102888022,490440443531351,477245765029976,490439906529369,472846644777050,490439904563291,543216462696540,208932176760925,204533591281758,208931637792863,490441517404256,486042931925089,490440980271202,552014705430627,490440978436196,481642737930341,552013629591654,34536448719079703908455,244119770468456,244119231500393,512434434576490,543221297156203,512434432610412,525628574109805,508035312357486,543222907768943,525628572143728,244120844341361,239722258862194,244120305373299,521231601340532,521231599505525,525629647851638,525629646016631,516831405510776,552017925083257,31947657338,33021399163,31408623740,33021464701,31947067518,31946543231,31945494656,33020809345,33020285058,33019236483,26576785540,22281818245,66311590022,67385331847,65774129288,65773605001,65772556426,67385397387,66311000204,66310475917,66309427342,67384742031,67384217744,67383169169,60941766802,60940718227,56645750932,302267762492004626020765845,274910391472278,266113224183959,266113223659672,266113222611097,274909317206170,274909316681883,274909315633308,257312834621597,257308539654302,547622564827295,547622564303008,547622563254433,556418657849506,556418657325219,538822176313508,538822175264933,538817880297638,279308438048935,266113761120424,266113760596137,279307900129450,547623101239467,547623100190892,560817240772781,560817239724206,543220758712495,543216463745200,279309511921841,274910928015538,274910927491251,274910926442676,279308974526645,279308972953782,270508584964279,270504289996984,556420268658873,556420268134586,556420267086011,560818315169980,560818314645693,560818313597118,552017925607615,552013630640320,379611858025047785011482818,18986355933254229854498149997875397,3723878398533908715133967536327,295012731564574974149791945,25962752021863400147132925538177226,27451673835331179581646,295005647204103767823323345,33588581533914097254983533853282518,311907879299243541086212312,23909610725211147210969,2416152795,6174249180,36780085470,38390698208,40538181858,44833149156,7248122086,11543089384,37853958378,38390829292,41612054766,45907022064,129756600832241,116561923903730,116561923379443,129756063437044,402469848453365,411265941475574,398071264022775,411266478346488,402469311058169,402469310533882,411265404080379,411265403556092,31289353326164871090429,33650536567599693697278,33650680691583862575359,394124871286943072905269504,33945864629959086248193,472847183614210,481643276636419,468448598135044,481643813507333,481642737668358,508035851194631,516831944216840,503637265715465,516831405248778,25962752060549764190503219527389452,2525699939344351588937154498829,25962752060549764262585005237047567,2357267556681259372349974155536,110874169619,86178107668,257527913381994995692802326,2079965361398734984301899256088,111947714841,86177911067,3060342529211794655077980967196,111947911453,110876397854,3050432971794649084212494340383,139587144321126226558567657786004550357399794487584,3733767402735228284338795843873,461828554846805744978694436,461828554846755158853521702,473913975381508598435877159,494455678061052546466844969,3723878398829110705291095970090,2367220645020199975997378335019,2060145022143449308805405741357,113021456686,82956423471,3050424500902124420003460845874,116243075379,301056917940763964056211765,291385511383846930658562361,85080409585223917500413821525277937978,2387033736919700929549111398715,278084965896596592349352253,31288614639056880046399,3268312835528038054057002471745,291386101679666085457367363,85080896343200216257398988732896514376,102286266698,113023684939,102284235084,2436495720376259463441191375181,297423793991242605182685518,308311653576219430940381520,28042366043830084112722,229723062631056051436032339,102284431702,3773395991840173693419877044567,696981374102783336584288512231770890441048,110337495385,696979375635865440794415236090395668844891,478750269027835068952154460,484784271504135513069195614,102285480288,3819501137640591714,308304126367774272855937382,162185370026511246986551563982979010919,113022505320,3783299521305122794240196153705,308303240906006947791933802,470287788290532664729211244,470277161668759962972721518,67797605706495997883648211980384342386,301055294375075096216506741,102283776375,27009186215327559356792,3723877189608053071708579172730,3763492480381354750471275680123,111948763518,301056475002715806500065665,3050424501049752422387882791298,37192671763905632932228,111950074245,102284038534,3773381483992414502928971338119,37634727005355653271946,284125610047548079492993420,295012731672674566863458701,10385831768338971542009828030419343,2357267556681259363553881133456,1881880445346907620353327534481,2079960525695456527984223687058,2109671086638305654581802668435,696982703330274003277621201394617241899414,302259054529800367040696727,297430878405763610013012376,3050428136091370625695795515801,2466237713242430244858865783194,3169281252668854067275066937755,2466273982050450724810612576669,36749283289814641971616,302259202175839138057359778,308303240906033336071000483,114094805412,295011697718145550341771685,696981374102783336584288512231770889916839,3763492480381408740881655828904,302266581756288516842918313,37488324078818037895598,3050406367162458202950262493616,37193104116044647141813,33650104160455031427511,2357267558304590876233798455737,308312391481982579375968698,301058836456188620449812924,84416119848346442007584596206913098177,70456386216624323759461067773664432581,372358007887384040822149575,43204940494870398008804077117526118857,115170382282,461828554846790351815905740,59818018515166774244110451217749119440,30506011840789780536677421177147858,4129908215306549972306515071443,479948568225676996370371029,70452816175774495827795735522111001048,297423793991242607867564506,101210690011,24989077512599129068293976579412444,479958604479581744309408222,400169500385016218778800607,70457359891139638563532955323616924130,110873776611,696975387951878086046353748768250269405668,115168023013,3733781910583005487027845075430,116242682343,3773381483992360453135567294952,25475914766627096899847914417197545,1938453072505124126963317885607733932200426,308312981777792938081489387,302259497341767518455140844,37635771961429442105838,253228318989209752806616308309103350261,2436488466673677722497690833398,195868859424670205243167223,303466651661380148934578680,2436495720376259463440117633529,3723878398533908723922275439099,3723878398533908688737902825981,116242878974,3763492480676610742045980365311]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 43240625467891220630151772208331757370401838838863236401884319169072650408896700273206311455862868925213850673737020504931072344228925648985890287013657646096875625052328972699407819352474145293776367312776278931405488099469892913139877937035007078826218000703383597958600262758074812085453414577972871293328216545380558805213285525428783532766136962744511558927980355465892754583445911951827186919699049193423814418128011571290829845486157552157633651331875103585780072307441629961580746506740740849183347807175769503089257973867338546240181651435583724386925762151114937627140820109628449426524641410825136311715561973503157576691081926757820035521562403827375716615174227462336854290515032270279165427007332336949017441370372974969588588924729364237284048532946442707877189790184513858425242941306950308582586537798323132497652060315194490898293760518561501502404495690590024053124714433002613123293940988477197825869905293271226064504145185098972325646141205942843046203868207957875101377656533125221448967038071177898192171157434460633110655930419009277910701819513224068640267402536354474635979065645556682987636219720786127038113670628885527087312461058847970092449469846607710095371284677186041021197159198984622192197205474982814341408126323305265349834182035626595867274485168360327453965121857771093118596924848541236855268088660447206819585188655743454016623788197268141866257670781608520401285758922927495509138317049982474089892287438423633817189380740252790960419076229322027425993589580186247858031633774357654482760285165534851799696793034593607765351130060876703124005800503129217489653244987167335490873589213505341932546161073637480039205959393622009620732090989676826988371511721512752212177471664139127666869304419511030509975304798352915787905049125443660584683904424468977746296335105946146282789607291239395981633255917113520874729545780555098272230048799670007732227623306333222520973148180148705834177424935057126020086907007368281500233788696850259497667236744965097881184156755966678956148797793759332097530132032707554920629180325467460344716837798469120756179025126557076531826300998490321525657480685200044846741431976930576597910509539894903075968595214097283451528371706801697945119971272342790419296776341781352699959161549125972531262400497575231748593601384826406500089618589219556836319179516138002232372342687811844158088429671147311448434107560865542129598748678139657809464455116930453034853001361490224344163905356770248037496511913837496514512826975379530570394337014608580751260599898617464066329967842808338389362696745289603456912395267304133227414573866345006228839525741533099248925918372287024186918799092323239343705709188043470328078135400023470546367863698628329351196770155454762171234455309569650578019210748102598752328120979079343150507363843417027101423328618522300406969691805083156722355938825026861689772647731559774797979333582196678094281379938043804785662298386457642159488021083926162466538039366594393851918578525980839867300136512646335751679994654068292695512615016452357852619533006082690683206633395464045209971019090154708383110757469561290882293449481400752231678206242977951025405443953283358695249254987538620797445662016719867561616315811298569946134089837296308888360230002039621619380426579890567867427505186205313415408836046260667529305029436144327604559468259104685361461699426163403569968100444146946444817137738090310704191584859123364983540073029060516883277816094266550106241096425427552196123447716205728954531837579989408798307362417258365499361935403006847517227192578646512308080957496724140832068764411883121396917585783132832363175888924056856940493636628591700181325145870215328822237855318435768147437113728837958609025331865876842072031888295994327842141364218897180608806713840526560621135919395114793298458107735582148194431786980421347787336917016686394484608936839441165923313729993550297074466342183854658420753583875701956479470425479574716330238978471654212127341115409227158791610050600903791738785248272171443150302492197440985516761537950972728057997368830879204460873247075290565525321131159932641251821243846385556288636652186339809945116709787125978085981756345635972000971247840860668298688901393543434113876113458403258689823860269244311292229271485496858498664259885821244747917231663735544859183151046163805180782561985538)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115169989120,3773381488715303467134850044418,3060318349957280364977865232902,3109852876785534289533021262343,25962752060549764298616000473764361,253892933046530587658666959617190629898,696982703330828645146361929322973008728591,696979375635865440794415236090395400507921,301058541308290038167605779,25962752096817538850997489246409239,111947452952,113021063705,36749337333016075899420,3050424501787622185336264856094,33650104151658132509216,2476177510334501825987165655585,113020539426,110873252387,295005647186089369313841700,305885979634683029876970023,241814238730091270764696104,461828554846790343225610793,2416716485041508486718147039786,3723878399419406482655862362667,372366714822651027402134061,372367305118461386107785774,2466199027616526871086307971632,305895129976429694563029555,163514598081719703039442565708676731446,305893801864919384413311544,34831632655246777520698,3050424501049698372594478256701,111949287998,2466271563903663596975080739391,696981374102783355927101626065837685215809,696981372074324490308988527741520248083018,32470161148251430589013,454574999821002989960434263,3783299521304906568672933286488,2436495720376259463439580762726,37487134778853996597866,36601258895891119215212,20284846164662158320711406885868143,23909718829193849737841,166172485690399667443894345174160052852,4540129834176254590,23909772878986988360319,32321614270791040504449,256314707179050564649095810,5709671416650001142840272022768066078205547139,270822406301289403860783748,37191554706249824998022,34240472037204135481992,3773395996563116707419159270025,3763492480676610709047746138762,32026394321216353145484,37486702611429177889422,459410703171527897864082066,680637185043761743939122031412482794525331,30506011840789780536690616122512020,33060384698677232177814,85080734133502650030519274997690798743,2466254643221347166923028042392,2515764992124333251796575064730,2515764992124405309390612992667,2515783127635229215281160000156,278084522940441686430323357,2218658173032152608243228480158,2387030109256473946003744887455,2466258271770738283597288837792,2515764992124405432535915303585,2218641246004390461198912328354,2278072040624018564600384328355,2387030107042054009225672004262,2466254643222373994235138282152,3763492480381408751883483222698,30108185147923100734124,32173968282603196322477,32174472685761461818030,34535655966782998516400,33945143970446965805745,34535439789602838221490,34535655962384952005299,29517817271173190390452,31583672463447323906741,29517817253581004346038,30107896891158669955767,31436639013189729227448,340930363831955191593767609,340930363327552033328272058,360275538129070279925764795,442483380261475680100225724,336094070185619924984599229,319167042135229309839872702,423138205676134613663027903,253902021312832249476518592,2317670402008572980256427610817,297422908529495076428681923,19554540751508868847430991642235599,1267801729533547841065361478352,3723878398533908715125376586449,3109856503562975099229216084690,2476177509596668168808595821267,35049271596843900279592537636475604,696981374102595161235098419262847787504341,493256788495342665231176406,493257378863210619048628951,105504412376,105504936665,475112864947218479671546587,106577564382,108727866079,489630601404366731524510433,109799248610,282920816586768161509872355,282920816586768159362388708,282920816586768155604292325,282920816586783554941096678,282920816586768157751775975,282920816586768158288646888,282920816586801147127141097,2317687329479129040465861415658,2317687329479345213251196424940,2317694585100622496465085666029,2456355958758781233551977091822,34536232493501968683760,30255578934535570723569,34682797512225863111410,25680714368654209061621,23319495072034088424184,20284796639806441709928708836299516,1198451700629332496592531133184,4169536812676645655879899419393,291385954105665107338072837,285340734711818994744169225,2099742175634949512620741104395,2060145022143449308805405610764,3819512132756706064,91354736381896747768182624607240354552355786461972,4576066273292423958,2476144861072528324441068770072,2317670402008627025684533744409,308312981777792936201655066,3773396000105323926129932505883,249913038346299138246847887147439756062,302267467019816075650634528,1881891329073773311748234580770,4288330689821401220373610631971,35569592490168375710501,156867889997223168094090569998993855271,2476164203885642158507327034152,2337478653039274712150934950697,155536227646769579642156153874609476394,308312391481982578569745195,2476177510334501916162689405740,2436525944407211570107343934254,264782796933714012697236272,308303831273901288814613297,167503012097160015910174668602534073138,295012731564508993519981363,270826835087190140470203190,696981374102783355927101626065837685740343,308312391481967185406956344,297428516934256593191146298,2337483489923144791385045078844,696978715322273223973710376501422668944190,443691420259010822885675839,31583672470044662272834,508966625503837137563947843,10385831797359241744817104956592969,2218658173474874466012257719115,37191933081186291553101,163513705180270131314024230653755331406,17769470778161000238398614088029008,3921925832277013384419533460306,32173968282603196486483,34535493832798366831445,36306615475246240863063,82955768664,33649959783549092664154,299847992103104139846980443,27451601799733551272796,3060328028448395935792596390750,3109858921414632362678089487200,304674986644565520563868513,37191734672094974874467,304672329250560599309292388,26043881727984345999176293940335466,317309547632615659758158690172641915485339541842367343,365107256982870868519883633,470287197976725500236960627,2832520458062155433599218324341,26043881727981984815934859117728635,183443280986085054783424260130090390397,22392978635996709780170508754621310,117291216067217618419757989511375169434893341102994,20447055915424219487674521726358420,287759176754973586400646037,287759176754980183470412694,4107742508908417943,2218658173031143797527308800920,17363723546047054487551114667234201,166172485690398457189837095243128574874,27585275530803593029029814809531292,2238421686427551918456736682909,295012731672674566862410654,3179170265873301733925773775775,2047343430893508838378135556919698744546208,1372175367907459352772892260992396011901858,2337507670653596706381431477156,1328615238961551985236105982890215088198565,85080409585200949090504828480282989486,265995560126495510560412591,1388516896887678726222996641882120607732659,631633201055779883844005971854961755231157,1312271051200812572689651131611051885204406,1350403942564537833399225782042702287705015,37487080986365644444601,2159163297520647770226830480315,144902403591351316127886677234905125820,15172846946064592977805315045987263,27452052210267646137281,1350403944430539332438731522341208832807876,24096770406033785638477357816878025,2387033729982698209565729756106,36455018197933184127948,9220451096103564276535734445806229433576042059053197988815,696978714185903634628921937929201616294864,298634195532309352269353938,27451889966313866499028,34831632655242214118358,76332696027358731559641257202510552594109107528916596548768727,25962752021863695313052503131853784,25962752096817538851017280992875481,277154422952952319775224271699652514779,2436525944407193544710496949212,35126023839124121129951,2357267556533577324573147829216,24989077512599129068293971209982949,1372184672503439754331684607323863545418728,286547741313379242513241072,11240887867063642683024572968393409881541841906,555397985947615214664174516283795818288115,85080409585228759254296400410623382520,34978918342278345528314,696979375635865440794415236090394057905148,1372184672503469469728330842999769879417853,25962752060549764262578405214032895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1940211699952948766456490280998585711128774183012166072785684322331331391490988920068044355570177843828520090988064615733337013965594646217011922677685461571712508338253549661857809164847223180432812011638874358191039048912167329247391993480903841093577270125040295333339657481812908437592654207924427761213877084924256212885164107065334023981822854739544251587903125613364874449489329105601835853690162522396809433095473955559717131691066800843165339596793448422588696169531391442066766325405504790911411427220122705501709396850459256226259103881471562602755570521226177524474715434555401308545969931729429783704110793495835847295301426653804318410416499770703269194296796234795575552552701784556193391853148646964601175018753500383158468820598816670728326598201096417300089964032581761279665993306030499559211248902051704311770818964733361798702761411742327800535037968740912904197815025414914508457767080349986236640028622861756741480048151789735793071177923705984831167921571478862347337873909436231526636056174865606645213738748243278135025455343141481900597289748114367062198383849850819627820612546547302362771792418809471067326487077089018325670320909553104903994324430639205035934452272581760926932964685593027159180390274932494663450813068849806221306535808164272747299526743760255522127953354966865808435688810894155344339148721549637478474154296595057849572606294391308256905174578811681385067481481908059158842088338251247312125533798410990515173085850407341103823775376655200265966202752620345759170895955329364092393966492245582895019455759407836065048562585819145040084130106422696119814988137435269381756077541300560635142203608444623540190703440838032832273027393265150361567414137780065390996920967172193169908784983634738690816474761213139707422227715173967616123591383461516572634385222486895998331752609129090289966290297188318720872168412123506288395096278712393310133012369632361647087531432614641811473320113796318838766699504871366061572519975685266963169665882469708028732183578144495251595516535151043101872743817269827668951227861806273034364917205630827612306395469125026562490334930906453339724914882734605565927181245744670711808989704939615808917003445738290258863421957410926201146813014821683003785250988207411530316859271814531057688132670160025164182979656312405729889628219490154328482959432726547770363938880988157422907613295679749871647950200820728769150805338664819703773838282002046632108845762027213485163015935592659251481381173014601256270819819625266124032109151246073555137473772866387238684035986910245578010356682646006460135200610148118052563294842416947306875708923630380029026761202497529622357709776341380658429308214225353689068912401218512478427854817870965529612916345179575642547403727506868108885677110773602722118985263973858899968535443424190056844291449692132308554798002062951808364066469696478334731999844438023965503063949153198493488228154613333004388270253752490636025353326502888594695286276641116155721383113233347858826911760843587562935276050538956845021391692117802952997804897082859586067387512028958457885224101742656377923833059650077902137371774218128452382908592918227741806923313254511493146425873715881069557764766578274134772508740162513210586188519678340224264821504247930952154541639332515368566628013296360375529768597313232555823070895508572816468238171210265567781665408447701943564654139838912417775254233712654769786258926852704403829251598619377687591972767633642767505416978598765705764949775791786689192551517791399632895477549033110221894365580580940862510443737585281597607904997301300713923652135814761051685899268276680949844316599775881721519355160298140756628527739216472709742305613047262095880473112833594036996715542368553906770735631111298055836647571683491715551841154281914336742643041793362926924929142644519210841227765001652297481172707912793259233841971610949517665592673467605510293114459653998)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10225193418219527299371861103900852836386578946086748230682,28042438110221288936476,3549179592655148062,680641837260320210849177688211651086849057,1361287663909043520254777381361671472124963,4120019202840044132796371833892,2357263929903800535059519706150,1361289658887129437629985866436475190383658,2218658172440847987169676891179,1285060426603059688532028570113119282402348,295009779833293012843762733,37192905966481298560047,2218641245414040607644678231088,85080734113695610434880810926968804403,2416720116099134423836301366324,5709671415983439944463956223211635852524000309,259947093583189105867265079,1361285005047542411262503788263600477312056,461828554846816746537980987,256315296249730074923406396,2270449032992933821782380903406934020232261,10348711021246370510237513185334371796296537160,301058541308287839143498826,1361292982525234388692270779564035243086925,691536856231969060364920366684918390985808,36602375944750834127954,34093618750726335108180,20852842772501821809555395412169813,4143813095423579223,273244834714925284021343320,3050424501049698372593137063002,2218658173032098565047700034651,4050661917871631396599383659613,3050424501049698372587767829598,18243686561005654557808087485114705637470835811,24989077562165678022353925388407908,3423140386208715879,24989127097901136785827552086332520,37193104124837518546026,3763488853161210035830299432044,2466267943767591010989392139374,261155133526676654541411440,31288920883831541240946,20365421138231644363140675460994164,34241282748907394602103,3763492480676610709049088316536,303470489178635823590806650,3723877189608053051911195858044,2227012519653604516969650643044061765899389,34535439789602838320254,295009779797257610433041536,85080895838114635599865756829499790466,270822407868612443466765443,3050435381382074904257051628678,36749337333015270102151,9991871888774186026587190152409919940752970888,2515764992124333247398260118665,2456268905473147156973986944138,1604558906218305766707298178188,23909790886787887797389,44214974365898902536844484252674918008472383722639,5709649621959030277442704766348045897815594188,51629088788524379838431528562890041847160938106064681510507726,2387032521352044518912463148239,2387032521352242679496432882896,8578357881232261385493311742306502283557549182717430678500579651323551541655270272733659087640063]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2463507527359818173969718768463180260766341157402310106950317669502794667563561511976395141777284843021133892669196022009956180888431879526409001811667301596875620961964280442202313767436767745379368207017841770531253257538533959795667856141534726997398439492576183615179521917662528929955287973569066535023712528981392888284682980258326672803442489010988809733427578045193879218935647720374445434374804014148320008128372657001464935760280248934291808119513007984836803682372355171987468139772950114544103071416367512055356951139346177488187250403579238499391055825928804111176857917468587335246009067689658112916360632651612742435971091538002636969204676730501106182828616107349874877129801723666464447969100911637705110202836646045469258362257251034995099611701399694489482235894308633844262918936363605383606248421772333512406641284719357487011763938221856991779260952974128162172242120866981480343025701076894889135173751954192439874504639082452957695559779956746327029897247601188014073540489725203225794588471733857626243404315758619257579882219609836333529760919533239656298697302722762440572978281796953407654646688083879589192552961507823694695170896399360043289398401308354310688133941597454908794345380817977137025222571090688787799351950660347550724708838592040177846897810998839225197392482918795174648261737090332151224056027359545613117482261974525953670988672528446264419031124107822740501033818744857196113682095655090267734785472393405723402887574278758012826748514860729046369996869367358517084931825379567033233446037551415702566412124367883256026322002912759558948826527012752908944756002114173672057525779925129475500300111998378965807183207727539933375667318366137797956958098010149708633273611664375398180347623588432713858409105048442032240225194043013596110299771258838344016174005180183224144294132793373112935960318306242531333308573849629343907575444982424293973550344335133562278345805308886557458105022026156369313074411652437126031442644893055720979186711706242853958475905676014159510945672506874821196696144338087232158991103402523930835623314471314247738901449853263703257406528018614303151582149535492350014692570278082978335234071856650050040034572332419473133125423414211171527676394533714601809122920623095321018762208977170979664260058016465323999172715310547748855005430341953685799249478365184328827892616527135581198096366285259223404549562297503401310655921060204108035864101631367367589205806690362288319652993735066828044583707968287198557980824651975326757437329418924469280835969191887744834648130853795613593494278965003988871878985767254774741059761811308808286088599940936989434126837010422306007601003725484738007734041906834055141259306044143776481632297488410330029866600880843100462572340370401746376499688690840611237581861220329848710236906011539090602906978779035456747246879721629149318703168983421436510045691802863325413328273397287307026584332131248468028029531721426480757515775729976178876621694676275370732496446339022026921685503892819918866117264833869241755615460744504443226494793863153430)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4288379048182855850182652728856,44214974365894249751705042562472903095274088568347,17039446328262478808116511819330506884757198415,2476167837747515529981718926935,4120019202840080170391631828568,769333375756538619965349990136896027272341345438406238,36306507388855183971940,2476167837747515523384649160293,19554233678300153756698561294374502,297423794045288006176937575,2476149696628070683185024570985,25070326037989090799962321417180778,34979170576848733148782,166173459780896683008791194393155671663,302267762492004611255801459,2079970197102013431823213237878,256318840042486368486102647,85080490189924980418096507144166086264,269618647533855360819271289,34535601934582855079547,2387036154918913922263687665281,383170293290662524400346080925110632539191517112374937,24014927624686742370886763183380124,257528356446190115056555677,33797732162838648166050,2505882025615091047742397355687,19797969284462789789188843412526760,25962752021863400147132925269546665,24015373314535170207209913720805035,745385576194940383405391461225181509413276579953252013,297422908529501671079777966,32027367213097422034614,307100807313237028031862455,3723878398533602450560311924408,2069166696128345225447508863867476994954939,2476109802076023411421133739709,270822407382285270320551614,270830672082147016885278399,81849667454010906777416687803055242044370350970565,226094661642538874787731143,90989450219101622767189100175044505970136272737994,36601078573765005842124,20284826335851861729320266833139407,924931777783629687219590047155542843048823326352021219,27585225980556892053241351174395620,3882326258719940343936451811046,32616690140372225660648,11062509097488693951017125307846814380531062509,33945143977044304172782,34535439789602838386415,3060255481682175350000681490160,37488324131594596030198,3297028587833333495,4594082886394812152,3927605124642084601,29518339688731844581114,37635645810052944598779,2387034943335700335692430055164,2525689065948707416133776316158,2387032527107626828289685722882,1604558904890050121407663052547,37634745028553745962756,19960278086147424687326398017050373,264782501767774642820323078,459410555597559907776632583,459410703171527889005483786,308311652477198167364376333,264782796915679820830971662,454574999820965605759784719,1267801733813949090692437677840,1267801730861713414372449490705,2169124850849731419436969727762,3367343204443599790203704842003,3050430545678850488933465331476,165508034338067274143234313648702625557,2990941722028486155076035450646,1267792054142494204109090363161,3050387024349236258299932612378,10304702129925102784113584255571739,1312287004208619690570958978635682527713052,10385792185696870026159227760056093,33832327020622881016240913838642974,10385792185693475230774514389128991,1263270388335738587675477683756637178697504,10385792185695836269885367168309026,19960169089388443691848181800867619,84415876746671973370733302711711668004,77103662238254380351997456043677521701,83086161774936595842370646887915394854,166172810535768285987940306368754325287,169496691514600756586147933799960254248,84416120006802767036113277992681084713,277154422972770233947747054236986677034,11463938880508502269018927886364332921744922411,213351479175056795790732156204454549292,11107110617132178985172921621992952200954779437,490041835666744533217854950847330830718767,85080409288071160260177547784528467760,14317775398827192630992840816747663542198671153,305892915610443749014705971,691534197289090749127813928426111381804854,37045548195469024040760,20203577843105996864890802501654331,11107099728096437515142092564748812680227067717,152215024054979782591456440705501501256,2505877188731220968510434711370,10884048715314325628350915348443376911242893131,305886274782577213576648525,2387032521352242677289356564302,155537363610271070067945943285973784402,279289906552890390252820307,1743228743095197694121862141781,307104351141907755173975895,461847149182795861154797401,2268180609716298261414101784410,305895277099881571392821084,139587679539010991618061380283449617961382667720541,25962752021863695295038106232690526,34536502762275232356191,379621450422038109479049058,274453169950472785764128612,156867889997223168094144632985731602278,307102431437614166920009577,1328615239042711351136616988286623524198252,308311653576219420471170926,1399410589795486789484453142734697555498865,1842265156787323341012868405106,285340734711847580704872307,34831632655246773360500,2030464684493664487332731295606,2436525943521749829174854391671,276871169560024181851690872,165508034357877941549259241934612731769,85080409416844729344488270072202434428,631635859755516942799583328910709858899837,383169560621908991149091840032848311675872798493054847,46773717442718462564290217525120051708465567176588,2386996251363792715008245798797,163513705120849009428325977458597369742,3050424501787622185336264333200,33059411971728812840853,37488252021223999969178,25680461966938727552924,28558900518836120726630953609336733,3179155757435102593695609919391,37486918810581583501218,275666374063410497268651939,163512407106055497606972960848680130468,11330128952832581739744382353109788392584157097,308312981777786339131889578,291385954105731089848113069,165508845664166816708965192033545099183,3050356800613450073411470661553,3050424501049698372592063322035,299847992103141523242325940,2981114375553048459934852585397,301050276284162521898817462,273244834859060263306500023,85080734143383198392956350007671035832,3842681952546502449131768649657,1388518230497150359338124037827282993125306,2525699947904559663630645041083,11106805688902250863211567413479196059434358719,85080896392756504340539633194451146700,3723878398533368230394339825613,85080895838114635599865763428180498383,4278471909355921905637561997265,19148545886652678083676173404477394,20690444828251811459250087950948307,3050406366572054293003138373589,2525699946428766116524559079383,305885979634683029877069784,305892768649057669907093465,28383405307590593929057871295254892655089063337842829296339005507011221489,3464771155711742422982159305790865222814337443003174989359935847798775,2545496106724847510302084962296,88066000842406278313203256935491996629456394524669,411425156850660683665431527701418054259811060449460235872162945023]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 738411099838711093395633368817451919169494804206150278382340274784739595132305470202952428517105361789705710960700467812300642596326111806912046761852214799621435151744223723943522392583909286580823554823408763711246927996448731246022038669106021899450789902099084319856894373891178360928912502920553497443094666443655058600869406528311683353387115766648540720531683775056781076059192851979991693349834067539891098654550404570981565256663806980997707973720169132041434122846500881004377013418156827478093997897852156505813719795412696488986554194969586292456510916148331806974648747220913683603077750421258764015991778713539068487808216697383059593033859848447467681166380149176387115861113583837166618631064880903688772361948734921515185891157924839074658813012682381307654316527160653231433507532702071285865086408065491473233991010277032420843712980571350965544369220770623129821889252608630314791561033458695823762924579927535852185982718965127369208897944306880692496806228485678295322898202881035946380242354646298735504768098176393987909970475350450690271772882779739946716922312529083416723999698275313194055316280022649571758605510030286580640289926164748602550492340139720347051932902267182535838512149779527760461677808470569736449890099227068594324863050779517943905940652493692433719728125463750566894901405225493549032262645474543282073617698638302184169940778251276914073659208301868616305003896688164479951752253468638905114395377233471647703288679084572531654852137763832250040674417322114579696868323979832679199246514979799312433345798558535168097314740661355814827105635507563074271947565544561538239232823405222666818080135759636642851973329088478492264357611003246916549037883669976417760151326036661330462712856993195466094060927221928309265875705782024177243247765400741598149743394116440889577112301879663428747666856447503686511292632702189811706347442814098484754883813497831753905977697341376429401080582786596994902248425564727918715212409988629491784234974619004730606365327117850446760603539827068408286838521250608907843231615577989455488352932956229821138984736952109409693631158408766156992853576918874182111896410966676778462370403670271365571411339471016759723247016852266693987116910872561457947128123405699010527094052432341973449797595329147762023775457623201914307807764560444041760303111211311007675040030059956600904906341299110407947158245068979822813642455264707726125627645325030321719561538463136383619887124661085609953423036596690909239964705171961633121855269896559641236864624472519811148434015548929992669734749988983342130724217941438180004192200134410424878708357485002377994763771126829163821127550070083353886788317445618414629867692668156573836256457229321610419508512173712628299098320277710139719886665011285551942545416586861663768516560385807127390370882565845639193860378309124093148943620983611863116715749397236886500294422190331417888683373532557106774861828792559796280967419069611231688200669926163364509503577348321741928907389740925449755737353907406996135054740558513024643392413187202196805705871540191887829983589044177335929715089390052688071223470600727697125922365310682645470125575518038645920550261055499785420041501362559200853546776224778665937155401534332949032669394475780921216891028166762976863949267753904337588749549984135011344670942365478034786765385303742919926438755692235929197420460208419362337556951815072318222790313196911988847806170156818276720248995635734637882473128396792349078563498350099322914291543993988417525847577416864124764901779348708325986557554333160022070753303354999039476380)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [117291216045431573434953644027300859516977863071833,2060145020667439529546261633114,2060155902623273661480957253725,3050406367162404153156858845278,301049538324314381729175649,3050406367162458202950262364262,3723878398533872686337485445224,165508034338052766885824985508929738863,3783299521305122741461758974065,19148912316906225125729595191335028,295010370147117773816502390,2198841455831238706829390715010,2218579583702166693220635777155,86238766766022806636503361471516809559723524102279,10385851610444499426982449850390664,26043881727983903277318524911261987,162184315182736186896179137331231529254,3723878398533530359980925163817,849412585440368900802466848523251121002796,3892272080959114297225393609005,3971500243473378634818937559342,4040824896299801541337764731183,3921982652528405034947448805680,4011114335356952414740185749809,3852658010328423739553097849138,4050728405987642972412481509683,3931886162216246466022165584180,32128881893141095034789059252590901,117292464925288271272839993879268486031638643546422,18243686587591431418082624043614464056018278711,849415244220879029128342661379044401092920,33183567182852490835319899040192825,18243686587591431824131793075525755283320281403,57003961191643238010352852157888464634633917700412,3825492040294549252986834525848096832944912040492215245119,6958513139126598181903083223097701277492255040,2387033736918908172859996248386,165508845783010271029999256279255357764,11107110622448441762810362592906628391737497925,56377825827973983312198,295005647258153567938287944,3525799527258447132141183703369,1388477019642038119039463061381837851859275,769333376291930731295465842115558753413412529376205132,308312980876996044913449293,86236982641068053545168335290757936390474793752913,6958491356401762521767549457091928376370993490,10750255137812723085256547275288498711611447635,34682689421438638758230,270822407724497255390910808,191033302783254999914649945,2466273990020326920764349258074,1822468994720084232015351912796,162184315222353895374032518914072779105,1312271049091154754894178213048485594143075,18012919148377662056769283984922980,1682441102953482770619957652218176937105777,3549170796561996146,27156904261108635736436,20690444833085301362569550825920885,19148892559434359068941996992371062,1285058431381535281484831390976496324450679,25475914804108372118465889325881720,156867484299476012066131989736880740729,308310915688428876219193722,31436620943808122165628,6302292200999905391353748188630241903626892713661739964798,2337507670653596743769121790336,31436566948994058131843,631603954388920033909855359428586725710212,103686598897603809198485245472714922374,6958409683981727960515708263115870955171355015,516750301938973870806373122228389244585609308168749500632597207443,506852768789916597263680814481119446702234559899612885371670632852,696981369477859118168224591800986089363861,229721881895335532666100119,57004139619388215867265233885538153246183450089880,37635645818847963879833,20284291498607521620078488072296859,526857098021566917632352698987930199820632818757343652,3825492039561880499452253962452067051686267471092315789733,270820635972375050818722214,696967412583883564673603673563082477541799,304671740017608549830662568,1034583358044182888875039205315205367994793,1339504276001264583296413718627334721575339,91354067109065052518825282350132896277069833312685,16633289379877747658523402899954094,51628990840523216631373501353616678625548973480063183889504695,745381921771547009842268616428543604655320405480708552,156867727846897155285223456461086923209,36749301304219057396170,15416453767772203485967539201743310,6302292200999905391353749162651373169824376362777600465359,506846741791300812164311140223227387155648060878622560168144214483,696981372966463282975253967034955984935380,68333364603535765109854582509232304711865723656669,50623036058978019283884414171721558791800980273748315148392946,297422908529473087269968371,31436548934595548846581,19960307762851802840660115499063799,86236893438087927687873876138768945955252216928761,2327598104086667907776037919226,8578325284181459644025442459142447776558543049687312672620217994491709401961379633549236669127167]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 484987165671233510208693783300000067173741296646464192119753903573350838231323979103459460502495521244633619389879156800844056013880245904920786423886715699258714998367262047350518148291563950361035139930430504175821596492398878407091485450190199166158236091707678597223084455637249524331129779897701790486341273726934223025430828421793137207775372361511511976666178834742892733467094248543746610833698274100409095478754887003383692985578134130282837224834357041500131164378929843961573274240706382243343654905169829453239977963730822760018243848583140504534437028390691813545306182216702085706447471061329364458092206714689719679760890816719864642047740168730503396094921620685170166499286488934763846476204778014606193227455896366674411119789853958388476820916355715728830510366348701951793966515168286179873072208235633942496581239985168599948630730384096721615119287727874189561600718396801243368139702361630161277137251150511225735363990466443246762303817481774596798054349560619672905196812890682458251686007189463879744649663557999928948707877128581820642894138360141850246406081847986738339886470607392130663158128688742151493323696979913916033864637353601054837817669872008579405728107070742537984521193799132216042392497437972490686743880237250845065651608579144820516042343266873345623497643777578836710120100848003755248036959420550486886410658832633436749073814465461961418856879140722776862985086440818647570584745670472824662380843334705463141883545090752024407287426936125437739301404632197314202557835324685160975362496357458705352809344986949968284859594072415080756029910184807484077624900971117853265553544913565831058343868869791593543333067948861254931364329697715395724256065074144085142881424187340441472846225581576067995143255710783975763595770881517308525226660746207642484471408440296044372535452811759718303077410324649059691278819420162147086253483672588680484324042579871412102584534394858754054337651740939076018250307472469425976457859166692056459932845186035507213536696405437989980170433719605174206888158528966026069906931833221286112217497671593721845094270097530439745811486505700846366393290153547860071432458882309976566499230199791920492299379432116452049002269002531589068848769577108382751829246055960969273608381938958523750749801341445427591131635064133223914300704632772211929501709294732265007699573851952437865343619413857883172069135793670362208713592766992931003297655950956391641069981319344408557421726787116570029400681714497048924570437956124321922089990490307032803035378794815573168703277148052516188808655502278017164838605791985698740376355000217708222153832774510592138881620900062504839753553856912324085932166956364590693711633758980918876301974505975616551352155147667814312916375676532042183580008951130505422361368722121601990350837316513950446595146280853672011176790153169998556550584817329723607860318366572254282479648967792863126512255349851758026595802273317776617705203359679856670632643613341118964084470469622186285312899400274212735344071833524420625883668202546839445544956729631020630274487918336802171156395032318908469536615844753536204586980769680739513625451143370540100377342318324918717631782452455823318438711067808954628686521372811894005498830002462381423666460616950877144261970248736)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11106990803175119096727528537494828058008984080,3316474990580748632195615454329124682444126781449595420611943339006492,1047160339650679627591563777146815137234564415691924538119872905873902329858017643879218420285,225278967157597736469595361758916787648199865519149622235894776610422298384967,15603905016938375450378520807371567027039146345281078812571698858711427517604694989416,2069065681615862216261681366424210197322407,4107749086650342057,1742414544708771805311025841775600055753390,1634276720863646549063301470992,37487135018548069374752,422944692965551213175120085663275321618428275532810040328506448833,6302382017585034933990679301701788647846325961957535783900,152371537579937049707227840671502975335476348460000,670544265674134396701611540216575851240621709722524643,84416120086030929107583693624746056676,8578337507391964123763342605548637387448905017093194228414874555060180787061427562591127109245951]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 64124954005147444166060571563752278060986809011509481807177082614506164180989616123735376187602854832735266033839332795970328705259308585244371029823024689122422379609748107506027263582169502789029632654783533417051217223569794880290112195250658349250810411372812265504139986926332780459966096252880334326722203033266868650695030179829220814247559185053494423556964799919053137750440664815849208737018352153558900325358046198041257321301154409872171591429790826072964757426250871993334050663133469748718429973142768696843126372281048270706731778728084300822347269360266778787103347598960733426983195791357661108515579783689812390829291988861236181026467313701469419181453349513974309271860491912381619597783306534747893712831284638689844945286637335293250611010680428425816233064840643316744673350031171983455236244209423230437554862782910292905847235075627446656628737368456457395750983654814473074783085873569723415262243458419275521933228758140766518916383746280825918055814391635992871552026046902012128872226932584411894963882780096024300138982670981056512201488838518741038270568655976133004988397409948923603671819637912362810215853117495630825659084383347979511626835280737221395853793510371579894013120981003085296862444460314244252235207074869844310943948685745677244742420095996537655795261315840963734418459211023063192192512743663338375162032051755329771414342949574475657170563046363961232514680794378589891255015837455012059186807664684933303929052787432014388312551344914936142341340817895010733595513236578797073441648785183507346043146161599770618343373638107787516997102365342496679694509069079368637677550921623938879679618277941832342477874579275746478139711063756628991053090440969310935810125704348488006502685238162010170635823868966610816379204332954605649343856196111042657678058418940251064372211703976552990355727936671733618856243763569162856653179534045667156532630107555040170329575398873803106508434666738769755703619073884640759801723874104668423026994016183064894885382590416122548060151390997596458686109865636563028322261223102103146988113090590632198619587521923007514145689543241529233258197912795197993036573626262208976145598133068046677102086232942500665239186638281521604841065330081767746011029938498997304357196162128625965277625843244889622371255343817031428474891331771469066647399861499689044835919410857845010143179160449757222929789097809166023800013506643920857034894062009198831831880826817052896703058205715307419700188511072488334912170316736465265732234387102249443713004702998665669681852919777108433543864120400573774901085345687680484014598201313062057806814528250656812080066013490102227127630998844754298334665216272037580481286099069078682836597267552308318689800570496773710781710194627499723686710814974920706615480637887488860663476681367731549848414045494332409030658782)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [418003960786946340332724096068800488893593874792102109140292082752,127827493440773581959695133566377150687448432861381451608696075183331898724475864827698394,189996176690332644202628244886124982692238181228219046325098285733903209507801120232316239,418003960786868524871545856880355572049167752381957071490018843985,90989227168092827447180634840977258493799979425119,760343312114854241062570520164694075355621599019408745,33059159596418252709226,1047162826266846855137352204544988120536065071769436729651499256963317448620194374244633550272,275658109363592732242484690,3464762924773795538330949563221353579575643938118584784111192748465640,3424293384084099698784171722668283439441385864965330920678905055419881,232516303910893463991836105514154756205125778457585186046889905478469579316731,126335037975360273658140436570451663939790832793427862575775096827224665221732693619645951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13879052542797690099010688548236587827985728418299358690183195223652318626102012709848108930313683075800346989752756191082465681871680535825171234505273270853760865956260535375324840929262704324005340275220141423290604308855489717730635101016983896422341699568761713836117615602740756046125024615502910857810628366757205948192374687777574296835054019085837731351480153469657265095949834443432348037481963188658151990754149869991227630542466599419773959847622872467832026316972044909903398764677512861513645385117034125593281348581843331403235470856504450425439032275881524556437760740573799780873087551280100700159112390224312882587768437973664627946625542790421575332544433158417483741752933906408465386682453540768145492987006740046728865650091293586247541236092556664233632683241268675379441505367156004010446699533156125724870740211857605852722556266326120266393808870256272250327503156854545570325481374667340985055741510971647655108330547326216878968392748878081319753272533606870580490689758555600802096944363359555964396310836800997646722617832323355945811824348770476091856933241905669019584516614535134375035956287661319451949867419490315035415333392663672256676147329043638613554085729727645699026714839750125126756430658824830096164266814853719546102228753530495846468165963967643107582357220780845960035239133256495354919568297097059152971291991403594912944146346587629334660914004291515527160114843018339742846044346736338220849895711516853694390169101681577669797691882294884757885927922757352141051311402660097786315339284321673752732302372954858895493165609589540449732892514767893881497627742485604122993352505170394008209741219043444261937459852355986448922289235061472156966062414353706239714628991623481270479367491214616525467803609838295848782261936492150237178880400234483516950957827795873207327065469734318403319269463830507466727139226439291141524060236681336405530716362371506338517959315495521194812268985614585920880869935437894509823939139289566235806588421605317688452676977495632307367520305259554697601460630701950023907138108795393645115401034951024680053811904431549849428354656130327054258422804036870748461875535351964565321579390289321283775909947354404343236778603098442056889473571907656135020595489013199091737040664893803740875562830975299206899858646270354818438035628495624514038378536983041403362205658224076405289155355409622261268174313855981334254961852131424805182110772961641112391558646415954055209898004990871545417337493174724611341155833351972510700317066748841394378463922855539261426507616069913495856069096398732962435443861623181375174372354880913877574275978809299696451573167906930462302232343182225778351678081173212461033607700617463178605773073864226152044459735623132380162215571057682401492151710338765627513340115207795629076643332784)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1257898209219372878658545163930,275658109363592732242484891,6302367045962083536015750254054271456787282560420368228213,160191122354913103394209757267808362358,210376115320593132181921663,86238588185802082461980683103909281828670297481127,2292293568228452359866552583058230631866283,6958491358395361057160304187082307336793104362,7552605003298996148501587611277978923784805389357117808621,422942081396894364209587453702338354475298334948070025086043561966,302259054529800367040471023,6302382011738849804461632659786958471525403837169608302577,291385805829104797376520179,11330090838548787679680933076363104804110475261,1350403942564537838235371818403174439133183]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 376247220742375371282011569273747325488827817962287979505540058321283683391274247695244700587714220363361456012080201079345833093711593381020151789119304828891492000274292199226055573086734437851090296849435735550579992994439496801373004422410845838352901163446509244326139465166836098421314522151609953459603033575797763141229831928261821843599158457698974812723239187342633536822391569390034703976331884239248622121566450229554375277540929166549931567348993305768732992106665582907045520980092333963573852255243050707628877035919736556929844464193378441251562711609184638929660081289932146764619165555254107537438880501400613504502475051142616170028812235227646913770186420243686411069839231930243471037542956147124487695797711776827825630483351103578596481110745950057949643070802234204770630758239169847890249364141216000193298645846931892838833931582387283436984777898229437226108171619210960774170227351810281342183477271870520158464990592320880945148316639837552403025546556084836895609813143001738111340564924716043060049514867464964113166698719459147007042486543196653756146970553878369197507428922395563577501704862657666739223268770044501995284373786696776364291790569886240606475089497375143855137926894120986411434905368263645434881151268916656755178518097685739617356034187139625938112675110748211746858771071649184797645786017825883820777103928849956011379040531521894482033831740385523656730575036064216097953733608417904443412866193697008844873580356595379109036318479206944404792156138840612756630011648200024583738478550836212966993591277868671199739276043972679479865247805822904702632687616017643911430635427296199172394064651434503573626440725289032919677556784237226142031828780684759770113352269391963803684213314867508672836682793040570963567093398308125466262995202675666011367698040484263162815190892109941273625562392994002026441383768748399421928535823435084145777280362878878392306809273370714999463250980622851318905692342056395759703697018411891192823183718118924259701447254859638361113774416374125204879992329169901493898662262486870891197452888138962933648060366934921450623482892423898346591538921572968313187572798729032885385504712777646511617702234292148554349746945977252071518057062554948099762120021004086944846622666820408923850147043529739419234898965365703465743162235088013643089795617287433280915793891116910725718710180095144382344037035598224274111388832824830878993512847443314264710054730920242418484936586888804930756566237667004564514934217778397258209929897408723702947444220856997493107590475733179694816603964287917172554365007777458016550287409785843821365953653255819443165200490538661798933539487038211852973960020460443648361806705693190577182883056002989406540595915230417196428380791233505538189896131801719708640510673317171286627548691635769756834646045536131416755892308563356415951756)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2109697680940103650995024863362,696981374021465522821229679394197735481477,921948852941771990783885206435488008131082279213801606,769333375756609400691186921425808648989192595696394375,769333376514938183280772073530915936139896144436011144,769333375979720298516037118134058697596335468292481161,769333376247329240898404595832487316868115806364246154,34831578539479455080588,151133585719689195734474893,264782354121709476276445326,19148862829525880379166502381559951,285340291827831633759871120,160191284693422927431077164956466946193,154207811066227980487726107126255198354,162184477422205975480544065952685105299,3367308141019678125708656025748,3179184781248035068031240806549,10385802025136883935279261779665046,10304672454427731124352693495111831,8438482729259723576646547417538712,10142205125085246017967721440157849,10304702149267915897954249730957466,2227012522899196102722949822173450369966235,1355841817540865734381934938523191705739421,10385792165142178875053005404938398,32209664899880449968965264942964899,85080409446521439331226377345578442916,112907960013295566007001484584640317433981266239656,1257893376467573485131124580553,93911471977828523387815776297900705082547765125323,2466261898843615266239899640013,1219655088395042812398844362936744595890383,57004273538210231855315483281895929921786895081681,7850782543742163672717024169863427083123499219,295005499630151183516180692,1372184677047283867656652486919145144262869,212686865177167964631703080961106026710,2545513032424336043826134098135,256315298033210503748821208,1267801731894731082500184088873,669752798192495387308341656812273738719547,155536227834967902260212982032114786633,36749859820935689576861,85080409486188720408187519901994623392,93911471977828523793493732131549073561082886234544,1285060426521840917223159052494453521686966,286547594045645034651263415,20852783346543937684947298684772792,259947093583189105867465145,30911660040108546434440618560201146,204719610611981313057763510885563376060,270821816563995774673396157,2545513033014703918377827082686,2297839181092961383599183143361,18824027328157957710540156440846786,37634672962157171810756,222469359995293901565764037,28383418785915007419083779891367504520706665518934047032217103444319543750,2981114375552940355938724454855,10385831803403281015463050269532620,20690494353107233696643382552437197,88066090088961827920267897758482594910057305874895,5709671416650001182430174320750046927195120080,1388477019642008408478520212255240272880084,308311652477173974347129303,2416744297419774144186211934680,2386991415808124235677608485337,305893801810869588326654426,618741051983561578488737469633438086093327823807750568452659814876,75529913572212106749075344370489631657590973939841945779249630,10385831787681637027841510403776991,3723878398533872699523302990312,924942008295091019492295063761605515922660407019512302,270830672082138219718517231,11374741344233143026665970424520516869722546674,152215024054942305891048387201085612531,18499102658832936652349835133723124,20852803126980523401078909984088567,1350403942564537838235371818387785034736120,2525699947904433569438148829689,31583672463447324008954,1361292982525135343816984098966796717662717,1361292982525184873510027553890273642750462,259947093565170309311275519]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 554303955308460640312139173103778970107358031421163527497501724003176653691608917830641135767057959153202736707628621657292736372858649223809944702813307004305171009306579089111440264283328204795227692939114317215469636938365374134601621094637371990689003665247326753167281653126598022771529272898839525960048880619331064354114050936795300517551575361854488927496461027015947870789090015489635655209869451749092626151492771676456711703578899627952522807601790998168886511683671519837028824330150780919698383484831225943074524366800262416400050950267435701665928361072638877265717171875882273553840297444808634789730797380173158285287619413700984159803164856455565470748360391944558315648587989330246930148219345668897393666953845361553350087569083772713228981222244744892002762235305574395366351996013346286706731319312368463294809364528868388077286807993128816449496236927389881229251221769391610385862387160042566894207847993877481726366735301246286395068158664674320953763928922996877172031671588439086424932456303397500017665726877885657295197888603684649181774064208498722464201675880139671561482419970260459107003008829831412943366670522676987243909569105809540164850498013567742149090261963441610947625061424076709706473906597951312514938812414059846842006369234815483187769400740397382169110746631315366970071870069761548087941578848203095879319561400521379209417512073771887469870265409278967057647122131649531711162287706670230426679496858881825087862577295784220404326341243571508166774671901184459795322855319663996420848565801613574044838376993810979445585039754896664243229892312692251850726187405370689930468736869942663488493533509435731509393201416043887004786945027426657640834505197994278482593401132188792074664862792938200469296235901815445412035379419269001014531154809292523310210797398089306937792749141261142383345173731303048035085124410721553932927922679841931460283332882131641284427730809520545384238794350129841466046406038914670731903217222424098529677030331615412592387143607452622314520662725760348519543292846941201529956347822334263384314880844208278414215490304508025983507304784543524952631392311449071418904921769712130756492576155631493655410202234440511509318925393500829495423701375890979303582059303643177225732577596367325324073566562471305531377643812958194644961556720995250413386380438202467927440965182839589264085601411446308779224712244625236846920653885660217515680239063829202235147532259650123981252998793750123715697393298422610009808008420025790414293239519130237657065536079361925851185293804926572213139896782526051789805085529564942175983896457456451103361088231695813876132177248254477756024333946419180107837838934790366227941266021334595807250294063122261155241123567483544577046784557233158170575543659964776210275972026178778503396565347571668451977243070027588109725320295793422577142259368856541612032027214624478423365091266790386788862246837248204336213024191213888562291135326283415778703835246743863907164124062064899752667637529046520362491456959840204433972698669932084069436437857289879073714937210483541721082888577344404687049409905877474822675609978537297826978651139601382736980561984447637937823502519581741421157654854290547371676300379709162)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [31731822944967077962240,419654286280940115933173631731898747582434223721605469794108056075,169491742517500391765453805984781574672,85080734143383199721626390246577938964,20122408600271945661452939466940958,19229834001948184766542715505779233,466979008735815243217974626929263898415239201728700962,2387034944959824495105736057383,763344508180630834655385001966659083182186337988911670,51629137975060916522983240666920293273885660793425544273077078,51629137975063474374030269568283253627507040110689965713531760,90623093402718368035115170676526742530928703873936,64313610598335804806897861999521176694530398430097,6179764378841642654581004851449752304142247408101702771605,1904778989944469816919165089733117417838007200629781731396055382057466753427842033,316485244147120892130823910054536973416196329109934314259060557044005232137364575816603025205412251311319680679814143]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4285438100838664118265496930782892293502127646942690985447120622511431968984193228447471526374514239484906848793589153084041054433115263395420995694654666395287305758981550302038227733394391775468869473904952726309065972617822207899515171052270640364669885018718446664893428302418770085906766533410373397072500677602470254785446824103312467502810075514812073536776737123919790563270008261210142435401041963918856093076793506114807374732557032839587456915174512310564171738253177118762868660513042300131431970966016440710119502199255189004289405458453592853139372655906522043776725719201375575642521799383422791326092315231382281670124300262179462828696194349298963062088812307959198789064858219152280165006608620478687109254464816124965555705480244883958328480701583145862013599184518592332710753546618397542988474920942730194687355329294415429274187974619129018461210978898568835702329020260630047418333704785937033468848913345212644228547672020225892246049954314065544742459222090116395800312488072010537291949566901040981250077990117499191546261669646183503071522862841372008987290316625748768987778354068447900120496558840137959911837445376839723605590394575344435282831324108766230957367675534992304640737789783728925771579296339038778335915816087144381764696495293348079229848702051189784135924810322694148310721790594567313772225582515518152649547790501624212862392772424448923564214885391074250701576162333621098217338788787475012196716613743914592543620671377326658354126919464385738449886539743945753355582502474518745059619943167982074217368041772084863521822743506856711543038446839116137457492747363121714603576818263216591817425506063581318776510200352078096753832686822851223172855501900538414085693894713123816708449515190472238986482573238876288387262260819725472209071523981473568518760755159257438523425125705312132934483294780704605306317471538799856431460356257955655713866213403191340819005985785024836063159881084234090831630105997313842202831534690795068715591774782452585596204825674731484190898708403624409170784735472534970679695570440254430270724250415116463664149487354447144198642850821121245013124590586952917649636439696452953189536801610792376726233098415870643955917236248563772915634591507337794146213620345588873228511292940079056455096551103894051623471977582446765741696761772401317114779665773690132814774222785935077739770622870610318290032949976316436111870525963686063792167010673379177062015684067361384918577968348196556786630409874869056281236331115352447774402504870669440474827389755294566028894989618962315040493320861107879854835792281640279687187136064909701195764511470752154083358366694443533800474953031746874599452429527342989032481881462894700161882840535715435740570263167978870705290652408191271031195826986741582908388697997613872071036210458313300504690815877698973090772)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [754365772113332378876609190552888327739582618543006832,212694653929521725426691159793784595575,33945342142024709743805,32026880723170248697071,31140950614475461436656,10973240797101630572086985925557503430237103347,754365772113332400810656270264753290916809390041212183,769334107756503947422177657397041682120933947449681247,34535710009978527065526,299844891680778949317240281,6302385006721303286496977620473664979263311241367721485803,163514598081719703038884139146092094956,169493851927738641124145873817514681839,3437807917433047079545455851704431279679414397164945358103187379070451,15482510454113339335542540619360921898096252091941196257789282898224033891493941749243,8511583838447543715709420044647317804267774300626485060245527900893001094459197896085256887215615]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 560835749384801075421534972365316145684588433316105573593991463245573898615425829553136757099900583276577563406155526517813676634689106780434141502242797263504466269949622910927173387935269078565883722842005286673528794307692819511126503977665741729545825984804842512824189900003392731453267117176340517800447538588976053244191374043586565706702591798250845257176172691982471817878900174114276525868195096607348803953020937806943824451875736041211446525316071740078243620189199082111544069166656580716218424424148205893962437764194563437692044673156548292351112427775193187642697563563573542150762461917447480841231982136146339793681858361309655184552465099228850793382788802114848137496426909168399141647957490921266591898228579606894925435569117127441609167270508766239672127133556758354045056661524530363179003085578712462939313071762787163788750639068437076663672253869529555221270662359537691459135896097015484635951189379082425967754688772907886729565481573155967390880218323724859345703500404957044807289418843222552804283080801237249890157538036471637590365449576251640188006488385607543657906580826500460419198232988327558732879401214588512998232340329559660831067349935689253058736927109042290807085195125312719607076867141631925525271433512922828753867112185193106322816550958449377490600026077853675055768901735249241069916423913258769750508778978111025445726596709526911577212510129456666343657927391214606714885445378893040617650784109231091418459869691797248724341071734891908639531332515883328231141418861364418349846435031885160633826286671047121437176530827619389365171382801451768191510186525310704946472609847632918785104319453224480319797629601182006996407483434639032463396771853602971201647739657090434656638994118703293199286354605549082979493670630625114271149542452756009359426944665775895998561291840842734601662697961463812010371849781001672703405947080447148295439648061022784241838591311825042091253922808561364292094201036836701219000923737977832945455846363019429580320358707519939579771035493429829965566049404054552896405337586724881560690930704768695786888082438006413573215285495713860231625510912627058305115919592832666295852901196663424232782863394215012412480600458046185562008618072211696741524926030769515508913472351448209624981794036322389709225147607570143781380942041741692335116870803394001752971088581327131711577732572799309909179280895712945110482794624536773371787427011572518402493097815990600052971741821533973609027663369865099488751723001211644525389659015850475483596678277898670817347027681215834228894746086043666515912882377837607062176824167581419663401655241969552811966323533403439075968194066893340702106357465364867636760311153857865422922648734594732897872501845997950304210375135849926868648457843405901850355339913535521198591430525406196051223861537894693863432494722339922766334564)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6302385006721080104817097056134512218209535114287072028434,3464772801015015646883960658738029268406014576805517699146682192504598,2270515502262327715239166976312189195298599,270825064560115206143387433,10225277227665946250998155351706396094204218457600857155381,20447125229186972518007435821360951,51629137975064204901667235198486320889401472411515164472256405,2069065681615862216261681366424210197325722,15603949495577304436482583042371001819302745873176302070713641025195193356659698050975,10385792165138046678268707366709168,127827554252941559687413306992366851463889376562538623364930221255530977930104707344115711]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8490986310344522874169340589346970249575347093617314303536760575324693669631497165349977449380680857378368424806615031044060592534962618739822450665918439881991572513038479259662620615338980964762773411341441148716422278598349462658414927746840527823404541868175687013223351577759931413336556261735961912063568765282543883958470842029048632358737910009001364159755537633683930952536420871236823423133944552057275003899477724099717241736222221844440253731345215888549123008993367377651669167398506841784217223700920596319178660036889408410957584663168487732767310291595337358355496093701042759272860858826657903731995206941719922158778217287899866652811576171780452836111900621034670203391274365175752993156493136267957906334203887488110817023415125203582092151217583814754916790120655216842683451468137449756820729994956537513256431263155044302013630820771451134399115202836960162129391917748243593423653812112489527831942339217870102917618298448226616370387534866171054167993414975688643555213809239346711839544402390388970051030557760766385478236953701595512587621115648451715305237992216582981012186004049453291921528933570250515633351566585525279026748148238225375043849868552420156961680389285150204248961928303958207944162349760668483585927873324536494140295294979197097623275608922621039897992446221339923186286945552160638131175556125066959825725139289763799485163295689138336873280411814214724296573290818575877475884183203095859182367091810708579808004410602825645553722796848766414717876164126826341075826001830083482028392927958859612208520545067159452333872392779304025906652420456663248392104389188532301646849987177956412541841116546155330747440478913005690995536399921949199893471626517843744688942859299559824272523908992863918775128400628898041600120650760106655445726067270369904459407261063880907861492161979089906425597024745359166311066011114708812242102038932451664174115822339222617982345611373899090946352819172792812076380554165042628940579728214208469013422871676019469877050289023913973443509602981035720408382739977409189220176686373208306765165487821987864818027706529802524270715215118312793016215019507997918481561466931851515110315839733095535830871192376862186734187073354345284170820284895684177416104816319562156683048917537271150079494313073390361280294538127942949238837286648672359259557919166165804677147903124241115863694212157084710776441904267750136953468049060062945540651199835821709537000753834747822079219293866696976319542500331241768222268330912139523832729878887039519033634635822646830623011820457834984552736483886517137504762392313428345865952585948312806499445021758366878341981885897357373884947571556312007800320364001988156233668578031082098173617912793581323543377964812635608420928149275436936059908518451260288487090279813398134404240447235154774505)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [696981373615856914604979621026630468970627,6302385006721704699910551171690212622192218911874829134011,6302385006721080273600474443507234206666591038844370299068,19797890041791246993900453969012925,19960278077684647973476274214414526,279289906697023172663290048,691536856232048340511687632346929394362564,287759176754980183470483653,466977912431072401070494263438168530620716368521275594,10304702164988673973479291074095307,13738614884112323591213040940630983244822227149,51629138007992567764732823277638870297359569309380026018179280,1388518230497209830032462206716756895017169,2525623776427347999349089085651,769333375979720298516036949721013682529610110210025684,30830530401702795198710924717500630,37634745028553745443031,93911471977828522657649030566440425685467433674970,3109852876785516261938224769244,372367009952535209028397278,228514579497248373164878047,218839925862963826614216928,304677644146900954252749025,33650104151658129172707,34535439787401395218660,34535655960183509002469,218839925989115193715468518,284125167019377330106542311,769333375756609400691186753012763633922467237613938920,305886127208576210755791081,228513103577578491305928938,286543313806511767808780523,228512217863613990256388332,228512218025776562190559469,226094956790444053603690734,226094366350518506822183151,769333376514938183280771905117870921073170786353555696,769333376247329240898404427419442301801390448281790705,484802275814621415383116020,494473682371538448780765429,1372184672503439754331684571270876461705463,2227012522899344655527664067824031256848632,4050728415875548197670886123770,33647816052534278269179,34535601934582582520060,1219675692970569363912616269401430289983741,116985045916353089963943431456661842174,20527680413850603741339889093716223,19797483953931865911878680916666625,20447125229186971148844974011099395,270825063190952745406736644,12657055529492652490049468441438469,10973240797101630572086985925539460442811181318,36602159508052907960584,2466273990020272877568820816137,493264757777030476095957258,493264757849096867300649227,12657273474646496345280767196277007,849425214404512010860423455293739280509201,103689601367738284494538955503528749331,849429868731055122622411780295229793249557,3882368573485152388556256061718,103689601397445212166333037499316840728,1125483417096914451555540328778172010933385158191884572,13782709960566327266280276266940394693213432094,6958529483315575766809496642701130823440836896,849429868568241241401600926959765841389858,103689925836745323293311094209580509476,34535439787402737396005,30830530399284500837718460707809574,12657273481902561029092044146878759,748378731548155945006366071413098207939578939913447724,103688871270337749187594351446072371502,9219960152857923187147639239332647414405662170871378094383,3050356800613450082207563688241,103688627802174991922594788109887613234,4576211425201858869,1677063048835365833618763097342465165633846,165508439887172154468094718562458806590,769331915013300870325190319706723359478235980809251168,11240817079022588852415381469977026179322128744,670544267012179108613936211629624276847136633521187182,11330150730907148180515918244501214447575280008,5493098625133259796449045018244088247212910069393304529294,3424288446766664509811299037597847076555205095740036605997558757468561,270822703088575216857524626,297422908529495077502527892,422944693088174813380836079602682535466315862868764397011590851053,2592649582979233432775549707192554401505736683888511861335288019549571535415341202501579130725147450643685609409025288699,418008781699194770247039785509041483758561725569989735690917521919]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 34340653626603821726442053637238216144323781696972221490325309440952746525381044303667006486637610369662870109964269611038152911450096905813119108398133708125369643539063601390008449088853439907960265182978449850721172151779972129270043866448266077655723459876659759612251100381925220985059799123149087507054396322022348805085881996809599503083940840784245171341274987994356177320616013951107813073576824919682133257368017185488255142821938537385932266459470446878844846702940411126595313593192547099262700771649475855928494478727301853306911808150652507610428860364102041226523416643266573111585037586657412773840662685599092222948660558294807290433274863663022225639364900900277566360124982384603162769517001060654187545700036071259552165597014017813816268067095666768610124465264364209906197038990567782052499215702742387580257252982580822689465281137103139341246970818709814221689359897083590447239402078259242275403155248596393472342731337190451463136882810264035189031052458273978773335264748680572526708629406563520212229916754299612334408927440754859232428365853358339769833739533923596759671666583681568785265011928049817556002947626570211420430994063847057455112443158028011349024830005459649766245392833659257734714568055077807763189371395269402356866536420956700527763425929834408071112732760353480446710873401709629504475720683908487662001706811566320144647331645231820158774500314847236093716886725904758923855164966946761465210025615821590482440795950317901818891945187483779016955527722908697917702601103461789912615756932283862722145065880128870027059844390201023547767558654259411719938940618134746530678311501415272463934610094693499264491954672984391651444343389673839480930154612552668567658906981203069553225014231916464625200199415110148218103717058507824737642213705317913910048190694514852020340402134377787126083833196497289497431345504082574500238475671955253362622352613336389492149265367353964858155143652992914599326058842561132228971385261513559337751563541747646042023176316872699692931068798201917595035530128374291925906682583804088459763743597111627103356268377838894980070447064469678043929263744702895868875775164244736211368265642059567503689006362744536391245777773464028660857835628275510235063186496795632159597637066338870162367789166355020413032238327304479776296302836218909478775097684737133303844713692817493284686382196108885086728253131468388126999086174111126937178296260692722771426838121249605161894672002698139499602812013172602609958630306994051714811600325557521676717058899752450936388280354388529789735135143698864372276026794056298697932370034200907419441743544759712696260966089846983605445759643962140531526692237425284571118821392485139244755978629472902143878359995376263841422684080104963260369054948428503710874130906189825523834958015402606512528199623982018555059706318937742547559484671456845495267547374615228550737983713273724636600636823930220199621715909021328447966277646289215859141238274515964112525976361151928046612477278771262818392584828976889956557751603132656059108824096078604028329531775300597779449225276661599013653350963739649547541973874282176031949870903304878772082768656512656469329406083832)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2278080503253122459715570117306,37189807122656219540155,2387027691404276312178948975292,301058836402119036642306749,308303683645916501410687678,103690088333706640049413444380262279871,1238086333625758402057611094720,422945295910596811450610978586072896401806162006878114745750006465,25962742157029449979542805238557378,849427874402085583040450475171248096455365,1350403942564537838235371602210602991921862,1339506933239945138193621799231560516807368,156867727846904408840717657774124083914,301058836456188620181383883,3050356800170584100454366063309,57004273527321197655259064727466291431526605138640,137388112438588189887150912995674580003311439456981,36602375933722696133348,33945864616753132088039,64283824062560610927020836782297058888977497337028283248552682,36454369571815103015661,12657114950614833408278631129688817,93912497986338210402956152335332298480438798592866,34536232493501968690019,278084375564744243287042920,84416120086082913803342902408424958826,10385831735697826784412456428415852,86239034614556544972368269259655918705180991695726,2971186667128732985179490134897,769333375756680179423506308213164015840813045401922419,160186821959136143689928186905718827892,160186822008662208479950463254288804726,270832296386490006026201976,32470161148235592412028,297423793991242603572079485,257525109368818199826410370,15416493386689754228425211498802051,2297874244812247170029719923588,27009258244327043115926,2103086490134293809280398559441948000337998920603481311439793463012256,696978713618045688164392671673345446292386,696981371668389068341547059902327607143335,153830005858558188855064876235695138829501859539893,1125538955407991090538326908843219766863535764618750903,960859872667939765450548531804445875434662276384041925,19797483952722939948142266596338632,769331914254901285073773976037665148996567774868155338,28383000808003156778158338279237051217786858528386446189978346389383195597,506862814016546059298854201504238757653618093347027777642088410067,205376111180572908448973145806877764567,6958529483313628457412304093401129386758679514,3763492480381408793662777600988,10385851615280202795499763614624734,310731571484798371939363807,170826487903192359331165598211961138144,769333010381129283249664554537083084649670787742968801,51629138007983797104430446001385747619447562002191992564263915,28383418767814457288529551108474082981140834610763655005532838654779468792,310731571484798371939363833,170815614788411221762017083292637998079]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6187311409673834005395930024381303195612109292698143849406126685689385403703172897824871548132078467892587765887269163837187671466663389430342147495719030473651803585825625881909192818305670577932594038964818205418492348802754936847042939119090252599676591781725103534761046352621136953658945968958321639588231494767974295084517049072648082575517567758276239100689199408208408528856890266395040300547203531070243939594948912219965483958084488204069101589175291110481589623383956584498381743914380008716386637504086778772997567359371885347308707103397168703865579847681460554814683262614569613384176669736635257790798679342806926089791524951421696801801958271343669855925798483350809632055479670696619831957979756179395310345561379225387403618103795005274342781656258618038851275003269571947389688395569506927672762808687851183828165868933562262921661026624713010696242730875499479996894039702081022234359045994098782261513123088870020142572323899129843890694840356110119257999096123609596840316876344456816875281911102935641613382992784182636929633171821620694306889799955194903618507504680988823412739883381228065595701520060175332655424185916545369126045269432464711404545202703661497655825892081606305713780754083151498761127133210489884055478582915040375289087432185683558746549674569638158162978390916268656958404733324013140004451053692823737844051636501380236881894364760290793804979695627326900905979084847980189963563719679904531090342310010156209484114275587341347411970151654879910668851898508293730840250690614583939579229894423197333323832674703130741545565636114067525921103686464891269672118044154680729132193050297325126552963434287456920855711601723385529510646648071593557563268895654768258832363313743731097731509832524393207490620784147387305759580405833267171369906714799880037201593858291588144828806350827277041606485969750294192536930108420861180356022541611264252683102939576876917599190927851202615153504286494218942156706714328067889080199159150474149630129408178874876141996922044958734673612088480703735504017711398577999686806048526035697010170294542591982355775555298790087172194815986809014987456005001165491960852660591899214697114553347406892571928594008091086072845034434718863278970873626829436760934106903381774007516844117269920981852635053722429694934085833753828231321274538143791415780144555562951919531757088308272765387528259181793206819080643151508472184287698790777698718043641109639410361195968904174242229353874602422441819978891536371593806871746660221160811942232109924913672595001161404985391086377238403696091632987954460488274274753685790700214508688440495245154744947784297617716772613858794338193956529129846300634803834427680520271699318171925249446147946488656884185611990707532753102750177956746511455020802711504266091600714182120204968239979378851578959102845250562273841297117857044356690839650911976468299961880860113473227103663097029735147378874608763085829083849235517978054265321332786404890928430454093158428737792910753887749196377460238323932610074227553503614408493370192632410437191589332621839868579722711284336928283561752)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11240621053782447811093171328805146005700258844,310729210013326560965045278,310729209580980996737477663,301056917940636395470990369,308311358410126099634596899,308311358338068505596668964,93912765595280592770404087003336466126207489813541,310731571556855965977291814,310731276336893192586538023,310729209004520244434054185,1399410589633207689896656484250169757281322,310731571556855965977291819,769334106730538963967820837565336625295050444209269806,769334106507357284087256498412575571518923363559812143,769334107131952377541372054112979554202720951316917296,310731571484798371939363889,121639047822096752981708722258123303986,121638642104573993119220874772873096243,1219675692970717926385047723152102835137590,1904750941136173959796106094047313293935498114486678021467658586563271221855399016,93912854798261386892926416906824660854222894279971,158197280390935404734946256411129949476,1355847134209004350923983900707865578319149,36750094003724708785454,10385851542738455350479259406708017,84416120086082913803270827221932485938,103688384413259752677684524388415253811,90623360946338500466315861691114514625012232498485,14317927847324904284664642995335456950452104503,2416723743319369188481472015674,769334106819741944761943330131479498385643890233191741,9724284714493036785741725800079024987686448475,6302385000509118326785598019905676742217871152521757470191,2109692850107017864703833419248,422945898512429266029110083016780590839855390025503579563667369469,8578361950828305104657576928654995777629191209824617359617550440922887554311208227754661127269887]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 965749036303854122338399968060976849915108337338413225308848178531421811421777515194382810150401919820108303992007493449401540859506458353753594975794360309037747016826909913129341807481642393067944314630704717584267414353559701911059780815616159422388867879551166817501790095306054312917030814103394516532748553685718920813437464161238048358285371406166350236451200587702307934462813154251837578928327807332544170773570280285321858913560221484763598269137266871109735030227816600144459658098602274019188000870768490526139938908785033357174528121762526814231624903160268713967247757833190881550772449393453063575986435693076076165983734132343474796757554087681059745924382643523709654845602801327233321665286657855684669825202601330054863326538088231738014248239759648488838141124517882503591977164213341090909412732456440077943930794130905399571486634585131615461756044627339693502995459900313014369080460880658612904307103396122946462744221745977567510615780668126585322497896446603827300282917739684391518197851452349348864554904750488788902456975354028772537219916145207059719732289205011222896655833626086907786052583852281829015328545980752679925832943412339249252782348157438523760205047334576354621670755834513943327514649259527364743275527502850398209006904857125653379345916234306354202439836346994037093686161884210834859315100328724808350486151402521189126360113560592083771691856474845255400476519529001160277167129782599886108923036122520451407809780274323193731470127283579440646210445977518216741846688667842405953174806553465518876631559176463550564176737318805360953109992327324726167966187770133909991815682374480580699319357048322314652258598662640058325046713532761929361807017416913252543394759242726263219550303595752163983694827369999918315563856084210588556281708437678411412400066612386246692604855264541260267734730133319117885942311622048724777109667026574253256471408820352725619744542498289238090836642222025583123893902405617092833074469715196891940125607616870067815176984059901663386245940873307545687972781898308238037810339255713493605489046688637403003771147443282175494250544068334078820310298914583885149491906713209696119288814282686398126415830342921519496506686135871054114282031324147175144343515569718002085461892705002084918060065868102290412678586898974803780976474988034933565261877008361606262016114311224935014348120280121304839053159330859650861355411883044238306987356417562027284619495190936611355809283856006916799995790693671852139911992550259880157864205133875686611998364296363744877087067179508177607759868826820243782567355212533833094937352732137156436398460508563802998172553571144900424410408856297651755770617522926470185935112696439121774886126173756207776715367451999141548347645887582080521774686947470557137959969550838251010668323157172847900903064510344205008675693428837092594359970635993162528619747055189458271417038073792394080311770926949962221686288530472897624386842905318607091292963241466307005948777)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93912854798261387217682655052794180650159546707947,1557319537208232106520525846639697545605102,93911471977828522413824303608983256941985608380402,93912854798261386892896653146209556713053491179507,1307930287967481519830592823324994599085776926253552663993842981693154072341857879790703226877,166168753697315988636279411020766523391]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 230105485985963342343065980932741688511065949777577493987814679575397428599161545510176866443118856152516665892780776055152800557129798829663244271517997389419246684055136907761336690557120560894806264487174599017042300522425406446332047091492860799445997858156172242456778070256186918661526162044390370935563444402324652173156293918373668074531648471160855230344212025007878742334040972307222853096272135108766647991508355496480089175499594294451751737861147573510752492787237305049917801525593431137825651833643166052320062372621522924113762987803763518590952051414079426135132301033886649427568089495482182440893691403220173842042486642549858942691413453408577287337150596224414772151563392930836095780221402048594522518281192716878980864398674356923379565817519496204692674413704632062959168021055787880863626439781435682001369078502262450943107540236538030766310334226196758662859390323667192759529411674307023497044466061704758301098097255216053890193173825309066812985818133277534942459190486548387561922485479707261610365919855847614446528215458074574815059486335473874518911053985908246019644801349558597955685268295037022455166460425513638398662293006986239212246129661960367255484818374652089301794519684103130032432203529675540123760307336354204710103585921440732234590174469811141314387539729010694364879520395699313148684150142453510749678618502373720229846969955652293438307673456583098032738514312313802039275385467956060195334510426162344973876427207685447960183230430111431572829477728096593136349339646845554142454582976173063925555679475971234227473906372668039270020034358347976763997878883128620429253622749561957233123852596169678726010277737751058561847187372397846500090209707437758066025734415201869464584524335862014004279622071696847977626346003089586889872324030397983408049353330012189643824857826647361657865269975490296741641313366520136875740873640852094333434359091304376156646595303107981197176648878184607702452736620100197575534431971361491249647184124208629878430400017781865267966170082185738034462922660221032079578971274973332264370695275594714302553562811600697784768340491454929483786602976313662222096110495815330066093913312364681074119943336792037797551188857913152171842157889418392598795782559283363779659007040913318914374074179514029794098919373550837156901332583429976452509496856632073355810213196699924041733999350681100036159242628656786207556878041216482216661418120882017914576862750533235156519194360110587295929762835682839313269014726588326801853362998720169823790392061637769296269551914537231863906044400593206511467992543940627134481339568417313243860102778423100889258719681256084993368448439070944448068278378155465880988691507455563692995652857018266629079607621318795830899272982986097904880070663064827756385316336)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1399389981893129980770115608088780957692294]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 391 s16 12288 (Replay.Compact.unpack 391 12288 30333836231389150515956060025982601407713647711012121956185637934195121032285984215871042822551957572164532695596320724294620134138305980976057470099135634709539419887618999918411413621497974089586510668193627365301058799488084138436832907032990595179946267208722105963980967827082248057986489223981976539225250442683758685112231883361808813062261316336468175898064414549082209014487746546485106031954751096630626126577676138630623983597606407902681030927782892261233042398464636984025748849877933194736790509582414713557692223454520149287663673392649544014446644702302229352389741771067393133830670318545577528517190949625490788278068424093682976684570403122697285990787652101808731755514727882707955274361020749656154430773720034875686028542207491275207484641616981528763011677822879957405894811279272554636107039193959055445843713817122071079374319794762625390843404979805095328446537770343540128482042533724236288639646983302918191754803695148392594325234756052533295015630744659267722769994108888424237335917527180676714548729864481259466282306895592948894535352580822867464297799243752720487175644145836676722121764328650220250236988808282104772715084065730355593966318559937436932385024170732221827773521009563205943840156806749268308955267141102301909783629854729311957022247068389802251190612201920986385304377166979973550476844681205191710080092827777726627684530107751381155880447537326052518403244568756940083255118625908208708901961504541993796486646691141276992630295696580284774292430013126139169612112163313948578725548725349615150720836760468383962222679167594589703156498584752294528047098904765207784839943095479898442449252133733028133707083548737885277218492102467050110791761729674118494967041041822963512170118404481128567453097004037990068641231425736747868340182044157593201920653959178156550162827523317109195566835561977196306241076868857909918930256258756336829474453148555408584981381269202460545169471910665908309987760834072455445206218347133807045170600036763331426128407065019422526963677528198627053077554967304760310841173197793463574806910850540503876670185385273258840794762430188793325956913528)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511847782520595442829027730227936344571142163398656 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12678
  rw [show get s17 12678 = 231584178501592337520581971511847782520595442829027730227936344571142163398656 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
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
  have bit7 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520581971511847782520595442829027730227936344571142163398656 : Nat).testBit i → i=28 ∨ i=41 ∨ i=53 ∨ i=65 ∨ i=112 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511847782520595442829027730227936344571142163398656 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511847782520595442829027730227936344571142163398656 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511847782520595442829027730227936344571142163398656 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=53 ∨ i.val=65 ∨ i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
