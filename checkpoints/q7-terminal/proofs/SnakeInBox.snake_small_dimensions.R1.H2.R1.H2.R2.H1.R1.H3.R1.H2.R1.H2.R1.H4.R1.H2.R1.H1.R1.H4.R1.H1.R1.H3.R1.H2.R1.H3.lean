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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 20342374440963) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 84122371432581)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))))) (.fork (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217805837) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 96217938927759))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (leaf 114908697043081) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29139004465171)))) (.fork (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 117108257235091))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136283269) (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)))) (.fork (.fork (leaf 7822230220957885309060) (.fork (leaf 1237015) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (leaf 50029859676187) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (leaf 102815008776339) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (leaf 6862900449933387776138) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818))))) (.fork (.fork (.fork (leaf 8043618171440365453450) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736230924))) (.fork (leaf 1302559) (.fork (leaf 122606352326811) (leaf 122606352326799)))) (.fork (.fork (leaf 122608365609119) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140077751713934))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 53328528793629) (leaf 53328528793625))) (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 88521357598865)))) (.fork (.fork (leaf 8265006124671624773784) (.fork (leaf 8265006124671624773776) (leaf 23641983311875))) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 94019452690563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627)))) (.fork (.fork (leaf 29140078338083) (.fork (leaf 55528894275619) (leaf 29140078370853))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (leaf 55528894341157))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894275589) (.fork (leaf 95119098552483) (leaf 125905424130211))) (.fork (leaf 125905692565667) (.fork (leaf 125906229436579) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526037914533249156) (leaf 1368103))) (.fork (leaf 100616656707747) (.fork (leaf 100617059377319) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 89464347826477860678582308) (leaf 101716168335525))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716705222823) (.fork (leaf 101716168335497) (leaf 128104447402121))) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438747488291) (leaf 58827831894059))))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635)))) (.fork (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 130304812884139) (leaf 8707709976289488486564)))) (.fork (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 97318524510375) (.fork (leaf 105015240155307) (leaf 105015105904807))) (.fork (leaf 131403384971431) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 26941055115281))) (.fork (.fork (leaf 97318524526761) (leaf 132503030849709)) (.fork (leaf 97318390276241) (leaf 132503030833321))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030833297) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 133602945179827)))) (.fork (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805))))) (.fork (.fork (.fork (leaf 31339638579221) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103916265447589) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002839869819446395028) (leaf 1499191)) (.fork (leaf 105015642841255) (leaf 7010591510958326464662))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (leaf 66524279021593) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (leaf 136901614182553) (.fork (leaf 9150449853405299277976) (leaf 1531963)))) (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 103916399583387))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (leaf 33539064504365) (.fork (leaf 33539064504349) (leaf 68723570860085)))) (.fork (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 103916399665325))))) (.fork (.fork (.fork (leaf 139100906021037) (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697948))) (.fork (leaf 9298023808194401632412) (.fork (leaf 9298023808193998979228) (leaf 1564735)))) (.fork (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216607263) (leaf 96111964126363120197550110)) (.fork (leaf 105015911309487) (leaf 105015911309471))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551866551) (.fork (leaf 105015911243935) (leaf 140200551866527))) (.fork (leaf 105015642808479) (.fork (leaf 140200551833759) (leaf 1613893)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933166964805) (.fork (leaf 48933703852103) (leaf 57730333745223))) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 44535388921869))) (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510062301387) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (leaf 112713566560397) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 1712209))) (.fork (leaf 53331750395921) (.fork (leaf 132505178579145) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 8265082710607389065360) (.fork (leaf 1728595) (leaf 102157552558725185994768402))) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 8043744303020015894674))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 121510599237829))) (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (leaf 53332287332425))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187708924056) (leaf 1794139)))) (.fork (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245001371))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (leaf 53332555816989) (.fork (leaf 68725718605853) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 139103053766869) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (leaf 9371954918371161129118) (.fork (leaf 9371954918370892693662) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929469984315408416) (leaf 63229100073059))) (.fork (leaf 106993846205060452603936802) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606435217571))) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 128108474425509))) (.fork (.fork (leaf 125909316706469) (leaf 134705812644005)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (leaf 9003074085041038983332) (.fork (leaf 57731273482311) (leaf 65428391780423)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 127008828350631))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 66527500754985) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (leaf 58830516477995) (.fork (leaf 130307900137643) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 129207851638955) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (leaf 1941613) (.fork (leaf 68726792478821) (leaf 59930565189677)))) (.fork (.fork (leaf 68726792478765) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 69826438324327) (leaf 69826438324271))) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)))) (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485231) (leaf 9372022478413690945710))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419363537))) (.fork (leaf 141303419363505) (.fork (leaf 141303419347177) (leaf 141303419314353)))) (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242))) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320677) (leaf 136905641320661))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 9298276040562678857908)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956283625)) (.fork (leaf 141303956283609) (leaf 141303956185305))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235)))) (.fork (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683373115))) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 9372081034554964132026)))) (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 141304224653533) (leaf 141304224522429))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358887647) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (leaf 70927023841401) (.fork (leaf 70927023841377) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70926889590881) (.fork (leaf 141304359002361) (leaf 141304359002353))) (.fork (leaf 141304358969585) (.fork (leaf 141304224751857) (leaf 9482770506747171569856)))) (.fork (.fork (leaf 9482770506746634698944) (.fork (leaf 9482761497348356702400) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935))) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3211543))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3375389) (leaf 3490077))))) (.fork (.fork (.fork (leaf 3522845) (.fork (leaf 3408169) (leaf 3457321))) (.fork (leaf 3244331) (.fork (leaf 3326251) (leaf 3375405)))) (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522869) (.fork (leaf 3359035) (leaf 3391803))) (.fork (leaf 3440955) (.fork (leaf 3522875) (leaf 3244351)))) (.fork (.fork (leaf 3309887) (.fork (leaf 3350935) (leaf 3547567))) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))))) (.fork (.fork (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3162443))) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3293515)))) (.fork (.fork (leaf 3342667) (.fork (leaf 3457357) (leaf 3195219))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178841) (.fork (leaf 3391835) (leaf 3277151))) (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (leaf 3440993) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3195235) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (leaf 3178861) (.fork (leaf 3195245) (leaf 3309933))) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3482023)))) (.fork (.fork (leaf 3359091) (.fork (leaf 3391859) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473785) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (leaf 67) (.fork (leaf 195) (leaf 12885426183)))) (.fork (.fork (leaf 12886007872) (.fork (leaf 15033171975) (leaf 12483387450))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 105562780467216) (leaf 105563317338136))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136349643374616) (.fork (leaf 105563719991326) (leaf 105564659515436))) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 105564793733166)))) (.fork (.fork (leaf 105565599039546) (.fork (leaf 131953878499386) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576))) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696)))) (.fork (.fork (leaf 15033172047) (.fork (leaf 123159530176596) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 131956697071716)) (.fork (leaf 138555109113976) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.upC 7 1 [5, 3, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [24, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨(m.upC 52 0 [48, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.bitC 30 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 30 4 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 3 (by decide)),(m.bitC 40 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 44 1 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 48 1 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 53 0 (by decide)),⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 56 1 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 31 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81369497767946,310099059052555,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,59379265671190,332092513292311,340888606314520,464033908625433,340889143185434,393666775060507,94567933251613,367281180872734,376077273894943,499222576205856,376077810765857,499223113076770,499224186818595,57720213541,62015180838,62015639591,62013018152,195732667797546,195734815412267,230921334984748,459649822396461,477242008440878,442056560644144,459649820430385,512430675628082,512426378563635,398961164933269543421546549,58794086454,63089053751,55033827384,63089512505,63086891066,34536232497912903700540,178141553659965,239714206650430,239718501879871,459650896138304,486040249208897,459650894303298,486039175204931,450852653797444,521223545458757,25503961159,29798928457,408630210234900743977504842,32174977212080062009419,208931102888012,477245766996045,490440443531342,543217001664591,477245765029968,490439906529361,472846644777042,490439904563283,543216462696532,208932176760917,204533591281750,208931637792855,490441517404248,486042931925081,490440978436186,427975384820241810414702683,230925093933148,261713567125597,508035312357472,525628572143713,239722258862178,244120305373283,235322064867428,521231599505509,525629646016614,516831405510759,552017925083240,31947657321,33021399146,31410196587,31409672300,33021464686,31947067503,31946543216,31945494641,33020285042,33019236467,22281818229,3664450022650534889795930886262,66311590007,67385331832,65774129273,65773604986,65772556411,67385397372,66311000189,66310475902,66309427327,67384742016,67384217729,67383169154,60941766787,60940718212,56645750917,302267762492004626020765830,274910391472263,266113224183944,266113223659657,266113222611082,274909317206155,274909316681868,274909315633293,257312834621582,257308539654287,547622564827280,547622564302993,556418657849490,556418657325203,538822176313492,538822175264917,538817880297622,279308438048919,266113761120408,266113760596121,279307900653722,279307900129435,547623101239452,547623100190877,560817240772766,560817239724191,543220758712480,543216463745185,279309511921826,274910928015523,274910927491236,274910926442661,279308974526630,279308974002343,279308972953768,270504289996969,556420268658858,556420268134571,556420267085996,560818315169965,560818314645678,560818313597103,552017925607600,552013630640305,3723878398533908715133967536307,295012731564574974149791925,3367337155829698736959615799478,33588581533914097254983533853282490,311907879299243541086212284,23909610725211147210941,6174249150,36780085440,38390698178,40538181828,44833149126,37853958344,38390829258,41612054732,45907022030,129756600832207,116561923903696,116561923379409,402469848453330,411266478346451,402469311058132,402469310533845,411265404080342,411265403556055,31289353326164871090392,33650536567599693697241,394124871286943072905269466,33945864629959086248155,472847183614172,481643276636381,468448598135006,481643813507295,472846644646112,235322603573473,508035851194594,516831944216803,503637265715428,516831405248742,2525699939344351588937154498791,101210296553,2476167837747515523381427867882,110874169579,305892768649057683332468973,2079965361398734984301899256047,111947714800,111947911410,110876397811,3733767402735228284338795843829,295012141304800008190693622,4209126706414113260082641113336,461828554846755158853521661,473913975381508598435877118,494455678061052546466844928,2297839181240535331792960917761,295012731600610359648588035,113021456644,116241895685,301056917940763964056211719,24989077512599129068293972283920648,85080409585215455019622469322819801359,291385511383846930658562321,295010370147117758516138259,85080409585223917500413821525277937940,278084965896596592349352214,3268312835528038054057002471704,291386101679666085457367322,2416750342639168027681126224156,102286266653,113023684894,2436495720376259463441191375136,297423793991242605182685473,308311653576219430940381475,28042366043830084112677,229723062631056051436032294,478750269027835068952154409,102285480235,3819501137640591661,112486027566,3773396000105323967912179667248,308304126367774272855937333,162185370026511246986551563982979010870,113022505271,2466236504464184582819367489852,470287788290532664729211198,470277161668759962972721472,67797605706495997883648211980384342340,301055294375075096216506695,3119739471842978618173023195466,302266286590364541470970188,2416744297419774144189433155918,27009186215327559356751,302266581756288517379789136,3723877189608053071708579172690,461828407236833154376339797,3763492480381354750471275680088,10304702164991478401066422056653147,111948763484,301056475002715806500065631,10304702166201142054406405964435811,3050424501049752422387882791268,37192671763905632932198,111950074215,3773381483992414502928971338089,2416724951802412891149093212523,284130628156466261864092012,37634727005355653271920,284125610047548079492993394,295012731672674566863458675,3723878399419406515654096589172,10385831768338971542009828030419318,1881880445346907620353327534455,101211345272,302259054529800367040696699,297430878405763610013012348,2466237713242430244858865783166,2436495720376259463441191571839,2466273982050450724810612576640,36749283289814641971587,308303240906033336071000452,114094805381,295011697718145550341771655,3763492480381408740881655828872,302266581756288516842918281,3733781915305984538622387294602,308312391481982579375968652,301058836456188620449812878,70456386216624323759461067773664432530,372358007887384040822149524,115170382229,2436495720376259463445487063446,461828554846790351815905688,3050356800613450062417428124058,3050356800613450082208637424027,30992789678531565930422283925426589,3783298311641415349487571767710,30830520495764186554687255288385952,1938453072505124126963317885601132298506658,30506011840789780536677421177147812,479948568225676996370370982,70452816175774495827795735522111001001,297423793991242607867564459,479958604479581744309408173,400169500385016218778800558,70457359891139638563532955323616924081,115168022962,116242682291,3773381483992360453135567294900,25475914766627096899847914417197493,1938453072505124126963317885607733932200375,3733752895034952956850417570232,308312981777792938081489337,302259497341767518455140794,37635771961429442105789,253228318989209752806616308309103350212,2436488466673677722497690833349,195868859424670205243167174,2436495720376259463440117633479,3723878398533908723922275439049,3723878398533908688737902825932,116242878925,3109858930269051490465220039120,28558900489821458297999871284515282,459410555597551108461859283,3763492480676610742045980365268,84566512086,102283252183,2436495720376259463445486866904,115169989081,3773381488715303467134850044379,84567298525,379621450313938518376616414,5709671416650001142840271284790201343992959457,23041728506161468258095874416710114,85080734083956028483959120700346536420,3367345621852282965716307153381,301050571432061101766021607,301058541308290038167605736,3763492480381408725488492253673,2466271570988042082564615311850,31289353326164871647723,3763492480381300654490599133676,162184964378319173067663356096038965741,33650104151658132509167,2476177510334501825987165655536,2476107384224474260752938897905,241814238730091270764696050,249922448552422044946299815446302036470,3723878399419406482655862362615,2436488466673677744486849548792,372366714822651027402134009,372367305118461386107785722,116241764859,5397335743342004957008384139956039195459457532,36749283289818937463295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 217512359434679783283243060025529288746242324235804915692109430534263047084875879969662553977924957503588107546585589934249605445997305565139593404583782734459857503080226140314118064099249394452380578071061967361143785317287618910525835316682438921675937592708632610912637119893194007855254585185342081523075236124992246306241904892928643938084382196197631180998038768434982433576200274165408926578642746868315223321129908059974590194816696109059270458882158082890564589728825905757091874707969977197037147316658567965718387207718315318536712994158691886265110250562989061239465545594035300543081761059704995232154301924925784108613534514379707944166950665724296278052854557715970988580644789636284051046587567825181688187162699161502090029465070394294056063598450360056816817173199280478835176863758292116684928405788748703300830673231176120235389387081524519059887743242665199022375442770090251372272936028928800188841559043782997074149186372786364036573807372816258769328232833927966684471676969990273295269511196084233569313568526170137662101734660109517356267304666352391536215692496264119511255864186146800498485726508924877253996622226572600763377853933149993310059948118150711040228601256401029368222127977384890105291564626941292357255598622585251478468202390855340832500651350642171751242266501233202008373890711976131765672440205501093304594693924440404368396934067496414535695694691168543491599719759013804098811106398938755780117796051035665631590538744446795265228239165798770471072756034806161616911358018291325243235585781834156735407780798607991675832436912865494239196481607915358085144854797674536669820177518729357835688242304875491392032738379329722295773211719020020042688281730299271826016459956686726564189576534766643852188735003418153236764167424846206336886442711219546635358552703605111560371369843133879698963549075392624766660792809947850659129232743517899044267690267410062571273842728788154414101121147055734517277922449936362776466210077862474008044132224799679915423471950436695058779102136128544229636833956012205151207750559849910475611907808129279406917875137753735299056094753987322967439202704682272415241897016350582438784391197163462983891302255279477903144839519473975695293160654550377841629508056399987526567684513834082293993377354158128040652714288699570634810711226434181392222877866406221614362318115445433884396861345418794340882413324619880091548442801102427838525323802810575733427841204619259275949971414262437399582590504873472054248129319812196963300412200635861916189667918611824818169409713704919404218795285981650139922651755904013086154223543872869177612924639284573488123029466398138885997800634581779238692303839908764041640161786922378195544697829953303547141946107874190714990445568758772470851354485689664499342593528734531383021962250453680554369297937981013307433444138838470930017328455260137292919572707312647681724879014087747555504757428307268595868830806138212705613154022009461769592765442651800760581460279697972958147635140435572688783880162487561679465805396786741578127124995421572877763297214655938655648520676274558437311005284189568464694109577246204935076523683488082938795510377752347570530402370632638673315675554978590028757088646744838305833548652489558701979875863477155382614256256048153554958263956313772852701202327576783089238809742011003058993980768928724230590405731682130977482227006580377212052795742862776554142928789524453383696138253651642997993535969306805937182981229641773330511496022290673057443052783522004274742482689760213226773925502154421808566670662591479381130833593805760350481429675215120067354211020226570754463320352288548102625038135260327408364401898725178688792888017782760764073358965240097704513534250869555397493700512478682455904777148729102592305065649532615371474461076395849457833317881865871359711851380466204165491325564683484641802389533247001407124196505066651171900142357303186731995930563993973387440205051152076546938465172696804681180146972219341152958079554027151307605286186477413664059342647594145009606752223652347032047059787123576130113654498744633300649068509673841641283899936768575764383158675514124018023932038012663076303840262266104805320431868887298501142172320208832004324598390192127802212908617312262210582091058375032539581317478279947349134519457182474911968817054279244661953385776728338443855225753857552652680513059516001604662085713658882)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [305895129976429694563029505,163514598081719703039442622885966909956,305893801864919384413311494,34831632655246777520648,3733767407458171298338078069272,297428516934256594264887834,691534197289090745499707799550777822417443,301057360662648111433388580,696981372074324490308988527741520248082986,84416120145519756447639098199015985709,3723878399124258614864468775473,454574999821002989960434235,3783299521304906568672933286460,28337117550869238256192,3773371812585659403318149386817,23909772878986988360258,32321614270791040504388,34240472037204135481926,3773395996563116707419159269962,3763492480676610709047746138699,470287197922664710911758925,459410703171527897864081999,3723878398533872701722326569552,680637185043761743939122031412482794525265,30506011840789780536690616122511954,232141208409159846461411923,2466254643221995685269370573396,28558900523671824005096054224491093,2515764992124333326563903803991,2515764992124405384157941731928,2515783127635229254868411617881,278084522940520851268702810,2218658173032152683010557219419,2387030109256474025168583266908,2466258271770738362762127217245,2515764992124405432545580159582,2218641246004390540363750707807,2278072040624667082946726859360,2387030107042468368978693591651,2466254643222374073399976661605,3763492480381408751883483222631,32173968282603196322409,32174472685761461817962,34535655966782998516332,33945143970446965805677,34535439789602838221422,34535655962384952005231,31583672463447323906672,29517529023204852634225,29517817253581004345970,30107896891158669955699,2505894111331043939924721013364,442483380261475680100225653,336094070185633119124132470,423138205676134613663027831,253902021312832249476518520,379621450313938522672108153,297422908529495076428681850,279289906697023172663087739,19554540751508868847492566442054279,1257898213499540007081870234248,1257898213499503969488221246089,1267801729533547841065361478282,3723878398533908715125376586379,3763491271455481050856539722380,35049271596843900279592537636475535,696981374102595161235098419262847787504272,493256788495342665231176337,493257378863210619048628882,4090301396164705704361229619860,4209126711137056274081923863190,4129915473879630650048376541848,4129915477421837873158001595034,113023029915,105507099292,475112864947218479671546526,475121130313705348586345122,475123491785212348228244132,484794307758040261008233126,489619974782594029768020648,489630601404366731524510378,282920816586847326348251819,282920816586847324200768172,282920816586847320442671789,282920816586847328495735470,282920816586847322590155439,282920816586847323127026352,282920816586847330643219121,2317687329479453365614562579122,34536232493511633539763,30255578934535570723508,34682797512225863111349,28337333750042583896760,28337045488880106607291,28337333719256258319038,20284796639806441709977091107197634,2505892906980683546669371757251,2505885652097600298778958631620,291385954105665107338072775,3819512132756705993,2525695107773648276458404778698,4576066273292423884,34240472021809630515918,2317670402747001198388252250831,308312981777792936201654992,3773396000105323926129932505809,232141208373131048906035922,302267467019820483630142164,302267467019816075650634454,2416735833167915194939288752859,27156778182317086839517,1881891329073773311748234580703,156867889997223168684656616128699699937,2476164203885642158507327034082,308312391481982578569745123,2436525944407211570107343934180,162184964348604980624268238839980659430,264782796933714012697236200,308303831273901288814613225,2416739461273719729718365950698,167503012097160015910174668602534073067,295012731564508993519981292,2436488466673677744489534296813,411048357058066173695496944,308312391481967185406956273,297428516934256593191146227,277154422952952319775224271699651990263,277153449070441320806481346283101098746,91546620667,291379459914951833357390588,279811905220486822755186768686405522174,253227345304788505297110627480798630655,696978715322273223973710376501422668944129,30845766654107052020482,31583672470044662272776,10304702164988673919436088834691857,1248192556024252897750059400435963356154521565572305689,460609592719251970575700762,3763492480381300674281539539741,24989077562165678022353925388538654,2436545287220307378776486646559,279289906678997778231399201,680636517184281176642360187802761217315619,28337567983399742739238,163513705180270131314024230653755331367,3921925832277013384419533460265,34535493832798366831402,82955768619,33649959783549092664109,27451601799733551272750,305890702469599640033039151,3060328028448395935792596390705,3109858921414632362678089487154,3050424501049698372588841571126,22717170333585195676965467746669367,1125473186273193690495435806302118689965776031868654395,2069121502376488532258625379062502541660990,2297837972314715717163786212159,696982703249649489134464017534816590238529,37045314008291889779523,28337495925805704811333,291386101481450518387626824,256320609110236663533704009,295012731672674566862410570,2337507670653596706381431477069,696981374102783328121069797064632454517583,1328615238961551985241418645183443440243536,85080409585200949090504828480282989401,1388516896887678726222996641882120607732574,1312271051200812583571164243902809201709919,1350403942564537833399225782042702287704928,276876482852898336196399969,144902403888464179111295630985744356195,15578742729772703643040896451089254,162184477481627094709857116144269267815,2387033729982698209565729756013,36455018197933184127855,696978714185903634628921937929201616294768,298634195694498312483771250,34831632655242214118260,2436495720228595419067758449526,1372184672503439754331684607323863545418624,286547741313379242513240962,85080409585228759254296400410623382407,295010370201167567220511624,276876482834883922386097041,2812770241374834219821772182418,19554590224376052361844830953804691,3109856503562993133419739550612,10225193418219527299371861103900852836386578946086748230568,28042438110221288936362,3549179592655147948,1361287663909043520254777381361671472124846,1361289658887129440048280389664088835232690,295009779833293012843762611,2218641245414040686809516610484,2416720116099134423836301366197,85080734133484510092530887390011888568,1361291651836617876370603615148014898779065,259947093583189105867264955,1328615239529489181629569740785372501119932,2436561009897618968197820126142,1361285005047542413680798311528592954102719,696981373615817302942164531988236096934849,290175846667452899757822915,10348711026563363692348696702363771761456059334,301058541308287839143498696,301050571432054504695731146,36602375944750834127820,20852842772501821809555395412169677,3892234614885201898028365321167,273244834714925284021343184,3050424501049698372593137062866,24988522910625383073479552463049683,168167626293139806569753700024512582612,4050661917871631396599383659478,24989077562165678022353925388407767,3423140386208715737,24989127097901136785827552086332378,32617194547928806298587,23041728536384761700718761183351772,305892768649057679571948510,3763488853161210035830299431904,2466267943767591090154230518754,455773889440793453876876259,261155133526676654541411301,31288920883831541240807,493260478438632557954405353,34241282748907394601963,696982703330798934589699265315005591983084,24339485793635942417321298967958509,24339485792427016597706669793252334,34535439789602838320111,232136189759849295519192048,295009779797257610433041394,24989127097901136677734560738087923,10527215014066920793887280893230545737602831351,160191122354921565875793815566815335420,295010812923025336249750525,3773352469772257303688146195454,3050435381382074904257051628543]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 40056697198437437141528549014669389001574551345908448392209163404191648197876408808493550943833000649362855941147062561922828475724058604788290045350523603557347546993168362983088623530020795642335633203361216208503233158050808529028092241259225756878149454297019282682766358832200976501102472153334759097415040062322384023621132312565137267279900224574532998088385094450020211109557543049220582775876889929970027141008645809489668346522038715341260576897393704477611485632325683421965425081084997497185519946297259998260437822165929878892435400624208188969365083628729366970897810082038892239860922507611727343018104404408277144656519362150517178838773599589716762477611275346685519205967516426752070537659476630822200993834531678302494273089474069862082895126274929040666143031856597461348830352323965358406314658814218391456405719997255017615823607777933490533970405029226167205803136387034284532902701167184359180875357221593913274184151425482773414004668641403073643098136771391051253169598541783906513089932793162649381270526418804709085853961463498707744042840415638416611484276393773004914487172288693880380568318828382988147309078486825339846519545489331587880070959470728240457120102984625385164371329260356940672199795136686746300052070140826968659574918338971231523726373251036912167700851912479722919791045375903344776416439502625942951996520038428738836167686884923200156977348297051668710489017533087668126426600362516910168098012668230238652803315359440462281481073644918328018852392499178455046178719986169170735258365781559243114572087994954873054798179579488025095593537225465755221015320601464530033244904947600182696880290260170664640400337515943776195532311161309617736415603760504999107584400650984455512618029313779942644950997378707308126890833249685275366620890510028326431879327165601042382332333323146389297745149087611089460532426470594570871657612710405875037152049470889610395797470259173508345885071436658569934145628589812445147046066531694155357805502522420592169505094365582397416597194264052051187173258944899729142977540229640221295989925462006130906742713311561380560850463989043701376858136067688509106603806849605109360145621613532432110802389136160010182080034093852417749039536090756114141675791566105983232778053790352394645837467950791273386657274452395186908690957464437702007712840703822645625589589400171126488860505733424501886853630947214847471262909339320774603461190759439572377812919105911033780648668913362181153878039037475743241644477992386371761543525804023867139184814619004364824592231356386600029309277533620349921103060166267675795144157766481616033535443991722622259919071774170067636507398905181906646802853093631744363771257708983694155312305106819162401792613087842294111241666549752356367909416526424820543687311043958446950822130467019644755529804864417450039036594668518089569454135896585557299622183124262390133511966758802654809550573725873116388664087811968541170600846302456409604605828608623542703334641366131073731427838760039673399400107873542561121587052521109911260968934615361202498806493863286962838955622354122233439850046993666643550014973743496645684646731383505486308786132069699421834829847006547057637076920049106186401324030098830512780393061595019301802468958908295656772696295545568250428863959942003299833192889529132935845901014300755170566558348826830807434849610091363395533254262835102432765664313900017375712225711804500745331813332493687327337346598545555593740012394078706440293216457971727836226915495224871444795206956534929663885915646748401675167044911689443512745269173947786663226956983091835473943718550414506249149471571284331430571150545121809556444228319090404248534311945749778328204006619446397823610612546165321759226434453218268906647631579451397794353608408564665387527748367073033225591748334093110455450385120400852779013874408709356605105063994646432454851804992867926062)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [305895129976429699126924288,1901671769201714720458137408514,44214974365898902536844484252674918008472383722500,2416735833167915194939288622085,3050406367162404153156858975240,3050387024349290319090063152140,262368634679266714182947857,34536394557122156008466,36306507388855183971348,2436557382677474330519436203029,297423794045288006176936982,2476149696628070683185024570392,2099763938661282206735015777308,3377203194720630711663431947293,2466258269556732706572237542431,165508034338026164024539543124255446052,302267762492004611255800869,256318840042486368486102055,74445774203715786664649797383481398315,33797732162838648165425,3723878398533872664338930373683,459410703171492704633394229,2505882025615091126907235734583,19797969284462789789188843412526136,745385576194940383406040508245691264496581225601831994,33060384707474399073346,90989450219101622767268362187481719517346709640262,3882326258719940343936451810392,32616690140372225659994,5709682301696517132684382637595283649372755040,232141061844209301687637091,11062509097488693951017125307846814380531061861,33945143977044304172134,34535439789602838385767,3060255481682175350000681489512,304685908918776304995669099,307104350277216629134726255,307104351286161486278300784,4594082886394811505,29518339688731844580466,37635645810052944598131,2525689065948707464516047213685,2387032527107716926675613652088,1901671767873459075158502282361,37634745028553745962106,19960278086147424687383575307228283,459410703171512495842432124,372357417537512892522468477,291385954105702490733384832,459410703171527889005483139,259946208121428378947196038,279289021235282238562309255,454574999820965605759784072,3050430545678850488933465330825,4129922732009214690340228732043,10304702164988674459868046803375245,20528274684314353165447461222388878,19797969280835568923860868998009999,10385792185696870026159227760055441,10385792185693475230774514389128338,10385831803403870788840456084296851,1263270388984785606976159265425265105310868,10385792185695245956060604315505814,10385792185695836269885367168308376,10385831803401509677656611004126361,19960169089388443691848181800866970,84415795567515960144007297550290392219,169496691514600756586147933799960253597,85080734083962073113039159651401110686,83085512351595613066579389929799947423,1248192555934793988723529972610682611881254232887858337,37045548195469024040100,20203577843105996864890802501653671,696982703573979861394791368157268372231342,11107099728096437515142092565397331026569598132,152215024054979787904118733933853545655,2436534410725430145565474985147,152367255374054307590207914121640978149123480032444,2416735833167915199338140570813,696982703574088819461061451322748981089470,2268180609716298340578940163263,37340497948865331532992,430393531643407235837727938,156867889997223168684656622728185386181,307102431815925334666122440,1328615239042711351141929650579851876242635,2525695107773648283055474545868,308311653576219420471170254,1399410589795486789484453142734697555498193,37340209683300512240862,1842265156787323341012868404447,285340734711847580704871648,23041778062448813961316353404703969,3050356800170584100455439963362,232139142337794793436517603,276871169560024181851690212,24339485790008722218605243905119461,165508034357877941549763662685065450726,3367308141019678070733075485929,631635859755516942799583328910709858899181,299841940201654579430593775,307095495515865831752832242,163512407106055497606972960848680129779,308312981777786339131888884,291385954105731089848112375,10526997206099347379422238043349551516364051706,165508845664166816709109368794273289468,279289021235262444668556542,3050424501049698372592063321344,85080734143383198392956350007671035137,10304702135967960400221123665073411,1388518230497150359338124037827282993124613,2525699947904559663630645040393,151133585647605209121985802,11106816582590939504150934732870630285139514638,3763488853161210035821708481808,4278471909355921905637561996562,20690444828251811549352871388517651,3842710966175805332278144144660,2525699946428766116524559078678,28558900518836120726630940724335896,84415795567515960144007345929339180337,3464769507796361100818448785393218885652946991628562894194282742060389,85080896392761338715544414417597961579,302259202175839142352950638,3050406367162404153156858844528,301050571432061099081241969,301049538324314381729174898,85080409377227021309897257387905947000,3050406367162458202950262363514,3723878398533872686337485444476,1328619227943643260345179929275338797880704,89162127075855619837187561506078106772426585019779,3109815400085126236027799639429,10304424822893084197823454422930825,3050387024349236269293706843531,34683914569881133913484,1812555803146926324958976578957,3783299521305122741461758973327,1901697157677070433971502847376,3050356800613450073412544402833,19148912316906225125729595191334292,27585226001109221282500412292339093,504140809734245323371353494,295010370147117773816501656,9220067906450461886765838620179689699630909472691001103769,61871822877515958724271194292014609189871693268112927157851549,86238766787806195355974830643106690422003485119905,730410298285116287018635625481175577769919798503806370,3723878398533530359980925162915,51629088884306447090355296547869686618134210395669889807193510,51629088935201780510218191617154871901310287403073785117447592,84415795379334563373445353857765774761,8578353802685431957786052873941883614932663980141583274301873140371606738545785946531787218785791]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 70944759674032698900342735779438690613509829404659531111459046506699982738437602427149095725844757294608204339685347395259083409893456615395451331198629855644091123442461287771220216094045551823406816774193285041916121167969487787492265012395058671289625587958532896220416767135225510915399790356844305767095562820049915806295542598366526083439966385738204343583758942052226046236120265736448210646352672995500837781363875369396435116229128274843791783468291702604433481104311776991693391760351484357274302758679702451626679886418840051987791626211571366070234592828279721897993219896260848257213885630731112770455678392991450144895929038799547476391079632437713584879634077767820020976566489195888510586254519937674046058974913065098954868917625095376947524616748763928283866360176541486400203668382986404704554409965568190372357040384593293167553716583976817893348773017783980747263727655278205885472417664090974790697383843731300391168658270429168426095614294045794862296705214212704761246411377964633887425785652915383928797575818401947905326530026429056490304120315007828672422192506662175686701940648924378788798230799746924677172224255117711067880436026071900082107637701868635298392334953652172611773694747142021744236776460587244265620061951501679806349053407628109539753311069423411750652294717976638833268351820875630304779162787234538704052417931198644168983857094796063447842575296401895329921864001006502306970970361241943040961286244059572199839273781847977844498561921257139120676759125485406978608584069166289673863905473451647747998837346264865929949338886780217019904137095758233911304680048053312251841686413428751181639286188132595177391299507141739328351313953353028856928191588763183329564627844175556033507063974474996895799867181657593330296704089286781098677116800899547599976108689234743702694824081613322397104651542230884386550456336080114166552373518999368567225502371336743607376529967271049287167735082541553708016036040054023476721814971147810763966271019339041205104156207026830004095456640005018448133045743466901258690925517165434848527374344120400867437130447968184873710757746357212139304317598584830978319199333642644008844884920142920036298577845818136119209853402836324606372135875525929416891107148750903378406869736623503485110955496791540038955938944452937820371550756632352214853626820352492125773859255577066597096843770116391921727307164417326328105954061105217686047632264127322586043779713299674602071100520772783911614579693747317029518346580702220525109269845060768708862257864555025979219337069771512208781287384849051895910819907621199144363713868447876172185708554546178749297197984039286924255698430145150741581635831233712840076841521732247954033654640953128106478893689891733755965749232644812182925506508572238958732460384054134757160518240046101090513948697031454997429524565795806391495684889179100893531832723306969234505609634339301274691324076413087282464688994869330205468222609105824468624473059998110473044956312151675183919352841192426170602872053493290484763398265134596663942560734672444385377528502510812723092526671015028495488019867242613390148217388564019843482904861164543378291632158714953854369627710408043301199295641188558453926183517289785965095925694409719587944609822142994087435512076246965516610947035548282809301469361317278866285842064270940050783400931463818036562620856828501407378284371520564743049403951161233289612892885007978639941688730441982827126280931822792184682599012590376271311707655836645968331838256357175632110832398)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1257864358263297914518566245978,1045415228786829455761797949068030960080475,3892315606715947087957032310364,3852701525458814919160260335197,4011157850487343594347348235870,4040868417629307667988055332447,3922026173857911161597739406944,4011157856686458541390476351073,3852701531657929866203388450402,4050771931744475763144120211043,3931929687973079256753804285540,32129238419872409224308235301197413,31885849523972140216861078991050343,1045417887567339584087673761923824240170600,70157475927621364842152951620961866080333196367467,1045417888541014099398050326985730058032748,8564166793420803048093654938728425091928102509,2387033736918908172859996247663,295009779797226828402890353,1388479678179248478311899987806571508799100,769333376291930731295465842115558753395398130866755197,19959772942531243344146863953221246,6228783314758051653227638200202211861935934995940681717393,5709682301696517112872505862614483629014390419,10385851610443909113157687534589589,3723877189608089100496201881241,10304662521891426120983331533133466,2466273990020326920764349257371,10385792160306032874743317551552162,32210368003878269464707326762227364,23041778053986333115929757148321445,162184315222353895374032518914072778406,1312271049821390833731057080786521673438888,18012919148377662056769283984922281,3549170796561995434,20690444833085301362648715664299711,61871822847584039994730934048174569593124309636803080646497986,19148892559434359068941996992370371,156867484299498984165461861715700356806,308310915688428876219193031,257532193477002053305341640,31436620943808122164937,85080734133488140559410610212701116115,3763492480381300654490329716436,2337507670653596743769121789653,301057360662522765765613270,631603954388920033909855359428586725709527,1047153873719823822328563375612848124599862216850640902633594755219141656893886598543458309854,37635645818847963879135,20852842771290977060072776491046628,299841938616372116359255781,1339479017504862911887697150365171695228649,10973012111399755795027998877694579765382485738,11151619521479013968128245738358380286422554351,11107023490221493640052469517211762977929172722,30830530399284500387288126004827895,156867727846897155285727877211539642104,10304702135968403554446448228341499,20203617472903584475651799695496958,297422908529473087269967615,1904772657012288117937257531592285954877836195106714581257607939860538741421414215,15603897606244664262145304908859464272778891162070300621355871890023647379994499258194,86239034538308701467591607020203508237276247234395,15603905016938375450385102825576343896271674266821984621248491021239267288305594439546,1901675397012191247867096078203,11107099698849445720747124425556550537959184265,90989227168092828096227656559362887418101805094807,33945143970446965905304,310731571484877536777738137,1634235612810014163531036530588,1248215940095051657335478030690127781386894068532058013,1355841814295224589920635538696361400604588,160191122354913103394714178018261079981,1128489725964915010551833495252864453897534347896100782,75532341398383558544465243397118192483684939870174590206220216,422945898169099380867878096214761472380517086723153386123856713664,5493038751064798616427832187099171695994821869197325146086,9220067906450461886761184780592653658528665131321676404713,10323464695874080297966032236394444301433887915604181194742,49419132258621982994000506890293094917042192375298254526486519,8564145012689565923378682229689880355033716728,85080733895780679736624040538289248254,91352416853920361252712813543569496515568677689343]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 13105352451906801000495940266625658224140010182605790303739352878344738165511866582818505504372156455258092759492208920110622246691324389689690275043402077993387266904792497515678929515807244010933879181125964935465274455385239056418943673663657897976961929760465614175667185875258724060085660015735925967239856077375652863488286091282014797909664346385865565654676593485036730819158488523556812652903537759765112812200437169881905426731006922663044262761880858366113187467434770212302334642844387724485092912753136318932385670457444633555261515680311799765002539754324439158520295144469128767538722470128492767319717402469110657593323775766709644714119207565384596899711384797247071598149435111627345157776858718724876368942553695264139049758430438510781107110599548044909905693645013331186968598559422059070073951772173830555814566552727679634137691953796620071916510728524196164840721913724780776788925236529791195738584547940573261052029127752188596741135279948908857042782801660161742313690437241716913975264018178375465308220019768049835333942124271010828152535357365939097352080470927495758396485914959356847649623409118714458161166871787357850125006261909365433336532672353970149720231653532000505864852446258163747015822917349954390074050686696045090484647411527714842618908529685892280445084040950943989749372042974529287058355600860782525666409763597481462332242339112541437501197046946204106857515285576546582973061312716653529815622543312099584465070601824975795734086425192762084419763037016101621518240040201721680977078062579860387699457754774025071113642979177224049469656270501497677531876510413069001979923015290904596754269116629802968779529386843080410795713689013124984942432947568050393826430093398430529701934053643559734046451406879750491335115625385406319328205119914932516388753826171542387847314111567553420853735397924240436296944381404263344083028377538443331303157929630280427184423500815744035975250125239534293743656694040700724582334473895242363461523656716209256527006056002665255195436584679662257960215089549521068101930707361821652551407872996051160524410816696538524616650759063733727005545126665210242120768496774609346212736429397224868884804706381468456489933582023427535592347215313269725154058659162320301871782276864286072284517313152578126189188087026689990919625240849620885954879025445826982246776708703089481625102514246996786522888863392868311969426092615369834157070682718539706904646935235448325810941036359715715988738062979330043110104781711719591382315386059130412064331530286758009689798999245583614873592062750063941625768863989736660384526419143637952932870816422330884528766016642531830708572345486028939259707393568019743070836943737922313571348788940194250466891532678197660437669977399890354335478927823502410419511473457893511704304897177934034022282818324070547737137105359357276272225618690558717859579540531383490849465323233308402660917085015851169342093041727174166085941635589104157733505627473567517232810680595832486589239336281273248623496881158405873626408533594735350466878429794887480514448411220747251832935387239661547077758010770134173872679891408322488706929208078576303039658316511523825350998585906917504534534348448411075817535717980)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11151418072988325348231544622017760805120907264,302259054529800367040468993,1350403942564537838235371818403174439131153,90258253102388690500386347769990405097724259080234,4708209471102550541980971089605759615477256836373792627027,3464741530803358631604940420778558457055400369444121700628793756916082,1128489725964904090276232169194009876416680074611464563,276872350007501119050226037,3464741530803358631604574822312771088825861622120302082721297873148393,232516635369979157245029321074103112492004761287698573153812744020164123564543]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1956768615540459134384629154477021649506525317563332326652566581214141487723085318848242953893794857610376877146640069987391632904550307993872653920883265478221318649431570835962689931019324510429145091599585082717951227973282295971881613934752554717258964663220210540714580803795693768767535873808767143093417224671798282592618243413089049466860727260135264719428061094356951242519813610578048119331176481003122785759289333692048683646699968287771147017867981939107848527881303132260656144482388542050661355514571509186225080660113078865448622953598098269052992259510428238418621946812322944076215309150795823685455442144932202840362570227357510625771138447572111949728146052976426499246074586741022362830082703160498611396126862805947593545248781696742254707334165825652809686653576273558719564913256318541041936140761601800338810434445432081521551627341534562837694832325626713220252945911263565012360989021011031193648144509366269569724015484924043843626137610659756559036417631861242875569179670263171588738368815629256196157770122710621350266754908866056776322419357463090321147105994207782959198940649037058776933220025778206648169093873315475263778341384374161920303647764603766308314603627185253015739773913235044966545605540548639438915084399990705762680336967364846493381138209633123928958777286748121068483353893855138764334721556492706416414210434519353098021185052400932907591559406844714344955664957408370727011750526387310611423025469692261013842194100672093495423289261831489759317906728350768682352106757113723305584731171183495189514574126741162039848760628424535379123340281229558270099680409128739190726206136241784820551234411324865999765881784187231915371456762128975265866713371395178858497459641605488364006183233808253003951783245172587955686806650099805000979455869294284602687763282237555529052961743935809241542971257507109074460206916296118381749779550005416896118508445371755546267302374462952999614224837361079531689128204149496297124891369285560498171162315176406699143165933301696981910812406047780162399732728593870803719585940563357708795203976282052710238430463797082253388340949143561111291248905459499452007343073133531670867137401550672652054126794364206008497034281992561826870677733903199596656182847494444651616303813057667114079296060815880000444639170012360286537953359085921392093529378765407163384022782256366732547870104319748824618573373734361888038075837265908159884061973715609043209608368717465974726863931994946912297394949736533771424064300207714999676799553148012491688965149766419868065706622456697855103050590679290109451164600079510527533126529808485934068308357588615056574229832864554398518209485415276353368159625184868335719289250233040413902503431910476929359763950665307292421763336910918101471184675580070183443712367320970952326822833474502960)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [769333376514938183280772073530915936121881745926560447,769333375979720298516037118134058697578321069783030464,36750166096499361028802,34831578539479455079107,372356974671531139325008580,19148862829528684590510480895777477,454574852247034997724977862,285340291827831633759869639,1267801733813949064304158612169,162184477422205975481192584299027634890,1267801733813660833923711408843,1257893374253856096694876150476,2198842669479695075289219242701,10304662521891426120934952484346574,1355841817540865734381935587041538048269007,10385851610444499300870662751722192,10385831803404314033122381105371857,85080409446521439331226377345578441426,84415795567515961472821514555293178581,2466261898843615327814699457239,10304702135972683325216325318253273,2545513032424336043826134096603,270827720116710870238632712,669752798192495387308341656812273738717974,155536227854777360888154419647360277284,93911471977828523793493732131549055546684376783655,36749859820935689575213,85080409486188720408187519901994621743,217632033277260507711707952,1285060426521840917223159052494453521685301,706470171562447216413640861789610167044150202883644217,286547594045691218167339834,259947093583189105867463489,20203617472903584475627605070977868,1851340784626054464984206805778353072544589,2545513033014703918377827081140,2416739461273719729719708130229,221259253295808386007866295,93911471977828522657649030566292923810263004519355,37634672962157171809213,222469359995293901565762494,307100218206544119268907967,10385831803403281015463050269531074,20690494353107233696700559842614211,88066090088961827920267897760843994341866429488069,305893801810840989211925446,307100218206544118195166152,305893801810869588326652876,10385831787681637027841510403775439,3723878398533872699523302988760,924955161809826997618558896934771811892736100497824734,152215024054974948216343555495891573727,232139436386788674066750432,1350403942564537838235371818387785034734561,30506011848043778176238358417939426,297423793991242609478179811,30911660037695417774273935373671399,31731822944967077960681,419654286280940115933173631731898747582434223721605469794109234163,169492148205331934383650076477307755512,1328622551013761495000039131164962568805370,304677644092602646525287419,85080734143383199721626390246577937405,1361292982525135343816983576549239942650879]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 119428351107869960675619663311871115396129252549824304122191957718689571340967520878186033258482823802422396945178562190920395798266876687197285871816347616733133887275378266640372105468859700194681623721357650882780746932376852445083811223363686440869654282155477062893225518159047410565535781119035689091193218400674279634394687714857818628703266390247365436028468364651370569698235989144403515262533615292182333744097349026016864854033469282052806062892223090941828542403073313405176525224815780353461519325824732805999896196650684595653071544485321891389141057868275403312291883509934671084777534974737348514974973895943735425592685625276765628680916291900858724778755502437672201641680856394834125523474959310394859128857281223941884743285764613955700542813795880125529809934925928544694112158081227809983249130376845347708004498528579558773587570262432065289088875334143628250803806138334192919903599338418165067371365757104755420466162188744972122622942627776409487819886075720269055614198890918475869244080090958010004525590274145890441938491644718094207974026981463879036592219341682973984692497194752008287011280799854974887870920859088884671754239889211474426521748751502757447091841112953036554949576511357513561762867806026428780122940660800298711386536439142887548606752070680190160726428719441506922916424463870599291857761742312127987803009501226180977359073474805774181501472743916067704123533335236462663193718524224133604865563774448905089683682748154352269241328291376982049505743760516309444055196090093961722097097548537955483621676707270823522981669903021061989748845998982797539810775048762712402402280165377271992463782861257305314971832914705662634528850285690327118369402941565723078631698742133435035981032059520925904067051731265263249370478190805391560344323300125822139339302912473718565059341179688583833874923552309700483046283462132557899950396927959682986708189769313109614188739626558317752139911649114369620014826016255041872223714379054842407564751218612082434373838670175143845206698514636011899993233299465279628534993780035820749780434618756169844573575598961224156328269269411383273262297762300893580308764014902147481654767135607498304960413175073580487846811192467405997990218077218365195322607785631694793829156362229975087209323644371293860887649618120903891107224707997850979035161113264013280832455432156395294977422009576463414593073413801872179138704165770569247300447550597692037479718387648184354045879996769714828879126511219743889356418126320522197162245021351865652850750508887925800479069881520756315330494950190733385788168678137510276978127898604627297362279457262761098916654347925694878040281191785735379714737774716624087922205510030070956067027088506301511871784795007018370976824376040876978574209747780420217040892317848986864016357622012826447118685792496406726383907944275907764854325371728876259603108743075039487942891589675230101983006113684014765146992210004710051533595318095988092377124838813363934552092617385460813237541855705793574673012855704736352532416473866349954752487854837139881720689463555863316011541959758324965532999850489041990108396373197398690883470252949)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2387034944959824541289252133898,51629137975060916522983240666920293273885660775411145763626297,28383418767816868602956039618605898880698345699543117808873807459713457629,575684125701249841253992471216652688430173560716655826164185394593833112674633882752762726458374571597311]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 205037511592544163470184666926988691110146513700746619838985882368014350079555817395707088699563209852349334551679730659402035083873987244720898555739561297671931772733216921213644786338833934537476059190371535536670715464317383718405312542077713095434454074181289638030610007427664031621544192321270291291372340132571187781457246204740642020963491149753118808768067069644509679018197649700256169368099137637651670421595158961528095836780721021157457915958938212755541537372469963798156698667682178408524515319286404423928094015197711872765359344383221917282531202760832012301151271470094122531690803268438845752446224652651591917045189454392628901085701949601543593067457435079069446259651341779134715256064093931126882986707801515175624623943968278921173326502995525914976538647357596404578259559172797512408078169865568731895735772047914711135124277623606526171207499798751402120008341687526670129143634075655070052618473560915375672915465551364858056086659741709500996838380948762122433302779857372184115162650978797566713395281880919809283346318403312731295148719677690477380149602438958556989427746020672893281211614303677303344896540741668866852938102036116230106256726540716430557210491804153066702319334446299486731276637019075102170790100355049346424549942654808563054680357696552666703020117928787173514058780713628268529115893091529553394869783211618292231505157389871620763671076161378070152861553171297537200934872476397815013679776656183771813020300109806297247018432965500257682590875500665972709994102966739016304831022042338378960132652497739975773189741552414211582269313741464516010874775483880218704089219416188145099009358426049269337079032316567856762126244459190228024630519279007347645615838341560500042076670219519685908221796510593232658154479353226237362308953756162394446645501524387646549740630432086460356803461721444496606715066281796588122052061031777299572327895132316609731398451885820871265845051505902809838488817963197661220195075641364397702218080946543948085693599823386559614511856310358882714234998659521727261098474360225614915132759780549382306406689494547633953570908059883777333583899701674912438582524897466022801633175322967193044010503684379891014841501905044345608674400954813287296179065516841328281524378697964706645914391109377093354843103574081188983538820911808912286696120647838141373516159715578510957364184024078638286746716803115129033314067421184268054246398012165529033590075476735296168336985135554584595917973831232074074829726771152493813014935251923262763444801285967310205595262278292564135877999063582424769961905439747251598859160977592252908573857721208898985799188408343409552871000847190730840185548717085582217624088993755574430284514703504558817697976585102224424539561012388289472131041)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6302385006721303286496977620473664979263293226969212034917,19797890041791246993900453969010535,19960278077684648135623458087247720,2466271569954772120498770583401,279289906697023172663287659,302259202175839136712204142,696981373615817339209939120385329359101808,295012731564574960190136178,33832327020622881016240913838120819,2292222449743672630152914331697530260070264,769333375979720298516036949721013534955657520533643129,93911471977828522657649030566292851732877757292410,10385831774383895787981550281203580,217631442927400348351373183,34535439787401395216256,34535655960183509000065,232141652194122239212691330,291386101679608872731811715,232141356848038860350168964,769333376514938183280771905117870773499218196677173125,475136182460442759760322441,494478995574276826555621258,479971885738901276459147147,33647816052534278266765,2099763938070932333387689926542,2268138292737368874524654051215,1361294976367178526699416910607175887789975,20284311306857666481753824161046425,19148862829528684230178511718326170,3931929687973421565516031106971,276872349863344127520153500,706470171562447216413640861789610166972085984663347101,217631442927400352914775967,3763492480381300654498920669088,2466273990020272877568820813729,15577900838654786720336648629002147,473927257325489637652701092,470300479866645750128582565,493270070511390095652691878,478762960676014545556217767,470300479938712141333274537,3922026174300831204135430168490,3892315615719255397562290446251,15577940457572337426774320805453740,127616029879760787607634872989960806319,3882412094814658515212719923120,127614975214273275823504801724095733681,13782905963209673726835232351359956897903189939,70157788263299324243977218177187485897248453074869,696982702843813119293798148591810379390902,1257893368645937798705734524856,441286260267961041140326329,295012731564574978445975482,37340443892466804989884,126335220263654846800530566572681867050478275297710958832342670381250828501243521338056692,126335280994277142577504614230077173317978128210753538284572221661458581995193827366772735]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 91254613340148034030362077187094172290718666274434996439791228566385972673250699315839261730730323184834458215434687418317068923125941467850791193143683087687847636610777044952003886541372738578135626620118931243262390436474794167606843807037977599892760042778101822957315988661794225961021291994441503325911343665760399603976903706789638498904674803669801723470229518608936940824947306867462091037880411645059271159722810525349577903392553126726040890878931534207028964625848828955517704778919940501765491107720971115689808940167022006043543641943394698313997876822417676143031330574725029978125311599267298613178998159464481556386270242593236190827995550448695708790320935636576327511579040804793354255177499169494062699142203723761256468865736176146706310940378271265094700731084501863086500512582893621970092698193098289824582817210351191811007290100779499422841966991306672109771140564785338110599126775794093249626694599276264924022764270033164306944077200605567200509274933649394252327915662809148103302544386932266079594228776958177535808071758011760128741590817166401587210436618827843374457271390142804627149013232316576795986375086824827406015222694549544766211524156623294858556413022644342784198511369308741583727370395171453081315959193169589616403684119248037256329998064716998023768872717513786649917774075072533424029507603035213881542695763534663170942584196428256227717147238803058742062550856607207535234575010343353791174050380906887899081197474634717833639771850007444624214586130222731422873176154489752018526016546556099012278695542022775799334744138999883014180952590461769131402740736551904691560707137227741034563037733077933397530942254594416784360271057008002301238894077483731739674722831484139188096152577162019820381124837614784982622074655654565608574509005711112731715479398166490742594495484119283962205246176733097714980152798724511908583389206633131119366047506896876003048649581320153771022415620474072411556427934317828230105064694561991079999146227151596793384614232740474684118113600950989811227793124237287378409242771640323675794161750458581624097731251418019445997199134744821319906591390812179117931106390836234697597556694330181515527755473833630879661332956024979952175596943213846948932092011483971885103916293587371319510502863833804257965928428266257982937507146114465291261003315826915214243513406428046525643059468792091484136318698533876041110534742926396480018406270534271289797518100248295707415398993529346410731579255954061002004039554344594616402546310654240049062285337274595370890966145582140389114683682384801563626429116143562826586542231419303550427587241052347024730135499925442072978363410180101125094143562977781531889753482241133280044955943619769370227086373171056456626644700409552421322044108212035580462788650943553096737487403158957144387098295472516100568419278572664812134839139600225090458149568536507384730775666573073683220003044356351998244920390911935566440193966653793211738782682528120272933045265420588342701633758114931567473493632633216928753464492231715153924435081839860882258100268643176063706486426343781828137)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [769331915013300852377853701433038057216191942601121819,270827720638989863851303073,304677643065920479614214497,33945864616762796941670,2387027691404438459362821808487,3723878399419406489252126826859,10385792173607021534202577307345260,1350403942564537838235371602210602991919469,279812310759717196690323006113727816046,156867727846904408840717657774124081520,1328619227943772031500840053561825533796726,70157788263299323919131843512538566310413762601337,10304662521891426229021343541240188,3783299521305122719464814518654,305895129976414305964138879,33945864616762796941698,270827720044578493034307971,36454369591613561250181,305893801954967178574832010,164176939994121418006511519848099488148,34536232493511633543574,278084375564744252951896471,2278051485786518513479669784985,305893211515041631793324442,86239034614556544972368269261427022335432602329500,696981374102783342633197795423546388783518,162184964378319172772299240758690455967,20203528323086868904244343497302435,20528155833606477321852210735227300,307103760558005563345084837,88066000864200967174638622512568631867370104070580,291386101679666081696850358,26566338247969645961656,19148892559436278196900187464540603,85080734143406167983456963770077585852,257529536695482281176867262,10883961592393515176935653098496457722015261123,28337495925805704815045,276876482798848541182435782,85080734083962072817891212690069266890,277159615279532289384752482317115498983,769331914254901285073773976037665148978553376358703592,281713513864487812422705641,217631885703307914542227946,18733671399277638645817884119964966977184637419,2297896008576269410524477956589,304677641894839429150712302,19554540751509311605379132490260975,310731571484877536777740784,127616029998601823485833074324011917811,18778272889674375373541249253842253452978070012,2169103090184600058136874721789,286549217142820971910406654,281713809678976314161242623]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 196218339220116291822041367762388368292795716453302628297350455357736348381680731000428007007566788816788958455242514469611813611854331685253141436198677310121002681939753390156061682024919339200868584487829131006486611357166905975446295185600351772742391733538717069088305356531888847737019602495114185764907653690419597063184823845583482874285455252423565773141536449112533550438443072503713685202918527711439158182856983758345307515089007653317870675075263213684158474276571312398504579548821233041191236791092940022866686719404565771117956510162497409031650364085394459153540213393863694143837940148527319417456929557142619727326378721354665696381326591216090672437622989647041208136077542218008305134552928155643685349881676706704205142482691724702420876426984455773676019649047394528770049614862787892977492566219661492626160299886102572462840584543044536759955589690992645155119926181904811369739543912148557359431994406023548499110093859991953723207004134702119780665054085594503115576126751805714181279636200978208599600121037914068449080829336717799480273488241944582090299150202944056835077812808300327434475745205800943489626004328550057454888121040619889484050385719736660357499033675257500426001629109837567535402394182776604025270125301688772818129349737775777085937844053506934743602878838446710327842334464755096682479566797326865583066306002064019894000297318862725208122552241608599769006987651622399491740363550061131812622317026233586498367046086322750218070469187761935606390708896553733783305963901884938375431804662821747839505970742829368663494028611676299826183769747798459789471701508403053944484703764516370362269016116665530551156367644401260243616810289819652696710036450766630906407606525459551493360872462291172510162470374696476640653520222526035377155146199113206148073949981749779796035425736779076172198194625564220142023703965535961638307787205859560126523098165928639644942371290936720989331864489378143829078513403755269372191130540529557105509539765458041746394279676350287058423477495246453090969006718573832757263460844036015481590404174056039289636084026182438895637607789759099594683951046822799949504650800341915087059079095647801088181325158667529716569907833988363194090595149078753200588112201736132444720673359235074136054328819568713206378969684883190138689459361450240715238853604367542469593827804657648516928738840497050178830549950326808509618477423451331054685154330561620608307883319057095967075383805862373075646966914344673690410067382270457447451199573332392890947829709305097661154211313966600014846719119532034297659842515005687295127965211433897483976460404565464667379481924862185841444471258531444352932745515686796813457033750907698502086283432535726228426087525626633501661539165963630897353234734962655936028661286873164670483565727905505487115700879179652683042815881169114192232016993022560159308304134377326900179873169265263618602153728924195882051257279344543266794128314996369007093617055889893357535741633436636679201755662742363144269511746968068835453717723378754396414132173687120)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93912765595280592770404087003188892173617813430784,305893211514984435713843714,310731276336972357424914947,93912587189319004525418954717442710980127622078986,310731276336972357424914955,281713514260855157166187027,1267796896192209237516976693789,2292269639852829002116023942870511641338425,93911471977831183060751939280644242553222168748609,93911471977828522413963009713044405471318708757058,2545505771636276855398585082443,10348792708290509262703721594113902437301920333,168165922263670768494848444349089325650,84415795379304339637605097185131405931,20041358196077470579637541043970736,757358197206476391659351089477151829839466387098477369,769322779602059024546626252267171730965335594194871216,769322779735863495737809991120012818060069650754872241,11463802731668520802468786913889341016978138034,36750039964923468751795,1328608592821474020621880139935701079696308,310731276336972361183011766,310731275310006506849575863,1285058432436388985455629214868030910538683,769322778442371255615266105207675114172514796814902206,769322778442371255614048685261271412245627412593681343,769322778442371255615266105247574388784452006969254848,939944692393636229937493985657758912722707768687895489,93911471977828522413824342294757058562709412291522,93911471977828522413824335041202140874933290247107,422939670205163310535427156898710334894810216075539502175743517636,422939670205163310535427178682764560879322462916773295524689126341,628634369274411299327628827320777059855963124038060192049600046022,6302292200999905326000260664503430346948359078221909500871,51628377710591224430594135363612101427589137704533630636696520,51628377710591224430599582539938827987448560200097462995559369,422939670205163310535427156898710334894810216960983217713801995210,628634369274411299327628827320777871172142221475247088046290412491,19797899936848342291484760625652694,93911471977830518446942249976453756890351936644093,2069087616879945814234500960031460167689215]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 76697724888948709097936201197670278506471398498824312654975117522045069344553402914203884276406364013148652850437104006208459777542296109544812347947430525260265582362078401047576076008746141715150769836154826348289751223059902219737380028252970830540754671032843599778023789328817240108852511293040627641737292748939964781419861068661587739555422436717251154607150222814317563341603655736896972937449640896773542848835056191664784964739918149676590493494741993493711082996745289953308906535481700010078630783343085836425981113831961334138179292246527777130961660533363670632563623752404619493973035218439461786091736467123925834621827506060567397614760912173998335450634525962874327371620128237321594564089845162290150185985890330840376610215885922211745620402298329888308518711028030935703457722631352868974436649402608052091458627800725605796565769969334773784236983941223008397738872313891383883974539769671466962411152886755728898213529686220156446847489042089515084625074169960574667872890707291902577708033032859778207579377937097771829476653664949656840567421816384218230023477600564365721133857638095085964844933481876637590166917958661834896725767865438743670124671477917778767037179573067262033464029661867433141755006101854330276902304462256655028064267559342474351397892836017869610121657943566601192860875017238016153817377861240091948183843041299404452772450001165552537577890366468316631136314384973477784234729588744492947380055969197445136105385619268525542519357366760226814059554079461354733282029412392089219126366385728897174201137848973067421795401050967641830557882275516719787727227247371598724656467897234632821490235152712878596753214521909728887318033256418680075192448560367596360077134542709578848320119776599503535271835073065776846216350131817260174728982473079493723203195132630925913079502049514126143120833338526505110344398632715620887839738740839963130771553755723253828558563632036366007376269071234251961584104493885769306194513913307566559457142213873768252328506154677525708064894307246523177101698043905171633728813982083423130050607975831465968787554936631967102814855566594347459131837329796931899194553484763948586627533866296577823112623297697704075918199998758434746109628116841718678166239001774487538079617472136684754113094196954477009303082100883822908174762560875739133873793928532462136000485671839730919109846329966759251083089829872640403414219214022288587018238225522301288645698407774919178042088978230654816441190177685381609603511639293435463345679459339086198292177800048708088387029194373106199773137633803916343723921210262091008202022116388623919680786167198142324775863755610160649329271238436729518071905063117020304693756255416214473868300212594123818407086613216157453441552064736465094210761182346789442470956916441600935714111933805290250808315225236666340374185234668384123205554311945916199176556406594658928121964636537599278835011347064336556172099840882181653411021182791819798779033439397625895354725880176529793763356361799773322575540856568471570535078582737340129508201836996694876844970952744671775998)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1399389981893129980770115590074382448240086]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 471 s10 9216 (Replay.Compact.unpack 471 9216 1063971547723528705436993707633074327845506862239862510718557731562663253315898443686311741873615266010447346883496495893423140373923928012761945262653892057135653257365063234927922211666604740511790763977694664631067642482262088247350153361941710402740451110422531724221280571876315748275673935277908681046113157177371197507047020933440729714789048192039852894116291248027745749816101360044757756724524161145455160270298668524749315569601382235572989431305343412756885484557310452094363770027467929122552294428142350152215080909468800815780350901781025145337025589036434828175736702329460245690069517969776418722875348157083375032713691310474557656106741261125431959940087574083798648375619613355889607240093949302392577906615037039056806878464322500379277306010025318390243533988406893099033670334105438647981356273673918386780763852588504939678958994848399555657073814521033764555910152609112070693680836816005572098874565504500502461605445097627954650134107898669166273930771356519207694697544971609306369115642515546335340034458140935602394761118265954169795147549187915339092250025509520100215676850093359653706900548130483574505456985261938430753370797343612283661649758823642214332112737895029074152531130459784354684538852385036018579776562818942849292154852604806537565515154609326723675755310351380996382802767109685457452160995777381972111035463586878268724869845908361537922473988423749976501011655439209500838484277721569591797053215214961294741343134534737946434446367815559083281472122804714878969208025677564163701150664676611976610703457066175193149619743745663087047276584171529027526555210500855972420752539058479395720993289656013862641403564674852814529608355590043599838378190975090069954394707003468490401313535825357463371588910054813999279616684228776818190085055746880151735494842529851081956911588100737388805700240483281577628622048565125320619065031415317963143188031841056585779669766742587169580747858666658223628266298151333086257397926641568495671846453277165961554048135127903057843591929626092067485853368647907934104099102092416071848970370235749673141127655284426142410325683108437432659686264280338777222895409689991873749582012131287773407427080020075528820425591917025090643317728894856588647161643228856751461738198883497615048779630593630940152620924269016044077249680892016702243684642543206319167622448516432686621969996926291168652296303866552673261214168605387359524751908017751705694772749507867302127048739122101487692729133620992495471439420561190192091926559416064369050213009777069966512328560294085275492333326439752698445175591709773842767609286876638536280163134996733)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511847782520595442829027730227917897827068722282496 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 9686
  rw [show get s11 9686 = 231584178501592337520581971511847782520595442829027730227917897827068722282496 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520581971511847782520595442829027730227917897827068722282496 : Nat).testBit i → i=29 ∨ i=41 ∨ i=53 ∨ i=64 ∨ i=112 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511847782520595442829027730227917897827068722282496 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511847782520595442829027730227917897827068722282496 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511847782520595442829027730227917897827068722282496 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=53 ∨ i.val=64 ∨ i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
