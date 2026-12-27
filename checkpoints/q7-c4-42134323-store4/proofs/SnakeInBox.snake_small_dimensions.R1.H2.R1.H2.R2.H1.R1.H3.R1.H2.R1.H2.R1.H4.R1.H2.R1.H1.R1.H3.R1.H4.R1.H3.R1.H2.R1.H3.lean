import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 11545476112387) (leaf 37934560485379))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 110512261243017) (leaf 7379454313395251101828))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 6346382602072256233604) (leaf 7527046286980775231620)) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316511015049))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 14844950634499) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46730922074131) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 29139004497941)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (.fork (leaf 46732801187861) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015)))) (.fork (.fork (.fork (leaf 17044108140563) (leaf 47830836387863)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 48929945346057) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 119307280507029) (leaf 101715631349911))) (.fork (.fork (leaf 101715094462601) (leaf 119309428007063)) (.fork (leaf 119309428007061) (leaf 6789122479188201341064))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787)))) (.fork (.fork (.fork (leaf 50029859676187) (leaf 50029725442067)) (.fork (leaf 102815008776339) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 15944730714125) (leaf 51129237020685))))) (.fork (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 122606352326807)) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425))))) (.fork (.fork (.fork (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784)) (.fork (leaf 1335331) (leaf 23642117529603))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 55528088969251) (leaf 29140078338083))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 125905424130211) (leaf 125906229436579)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))))) (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 25841275035683))) (.fork (.fork (leaf 56627600613411) (leaf 56628003282983)) (.fork (leaf 88859811120685952352403462) (leaf 100616656707747)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 57727112241161))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (leaf 101716705222823)))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 101716705222821)) (.fork (leaf 101716705222793) (leaf 8560081976655523119240))) (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 58827026571307) (leaf 58826892337187))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)) (.fork (leaf 102815948431523) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 1417261)))) (.fork (.fork (.fork (leaf 59926672416781) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915728511147) (leaf 103915460059301))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 8707655931444491223180))) (.fork (.fork (leaf 1433647) (leaf 61027123585063)) (.fork (leaf 97318524510375) (leaf 97318524510351)))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 131403519221927)) (.fork (leaf 131404458762415) (leaf 131403384971431))) (.fork (.fork (leaf 131403384938639) (leaf 8781505959783715651726)) (.fork (leaf 1450033) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 62125695639569)))) (.fork (.fork (.fork (leaf 132503030849681) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 7084346957107568115856))) (.fork (.fork (leaf 8855301943827497320616) (leaf 63225610018867)) (.fork (leaf 63225475784739) (leaf 63225475784723))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 31339638579221))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447589) (leaf 103916265447573))) (.fork (.fork (leaf 134702859493557) (leaf 9002839869819446395028)) (.fork (leaf 1499191) (leaf 105015777091751)))) (.fork (.fork (.fork (leaf 105015777091735) (leaf 101717107859607)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 31339772813353) (leaf 66524279136309))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524279021593)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280857))))) (.fork (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 105016045559979) (leaf 105016045559963))) (.fork (.fork (leaf 103916399648939) (leaf 103916399648923)) (.fork (leaf 103916399583387) (leaf 9224227823600260169882)))) (.fork (.fork (.fork (leaf 1548349) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100906021037) (leaf 9298023808193998979228))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 69823216607263)) (.fork (leaf 96111964126363120197550110) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543)))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (leaf 70))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 48933703852103) (leaf 44535120453641))))) (.fork (.fork (.fork (.fork (leaf 48933166964745) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))))) (.fork (.fork (.fork (.fork (leaf 51133264076869) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237843) (leaf 121510330785989)))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 121510599237829)) (.fork (leaf 121510599237781) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))))) (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 53332555816989) (leaf 68725718605909)) (.fork (leaf 51133398294557) (leaf 68725987057749))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 123710025195735) (leaf 140202833862875)))) (.fork (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332555800657)))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212113) (leaf 123710025212065))))) (.fork (.fork (.fork (.fork (leaf 123709890961617) (leaf 9445746397716005191888)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425541)))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029808136231) (leaf 108203214782563847118798886))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 57731273498665))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063144)) (.fork (leaf 9150666052578913616040) (leaf 1925227))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411962059))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 68726792478765)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (leaf 1957999))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 132507192090855) (leaf 140203907735787)))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 140203773452463))))) (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129722695761) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107185) (leaf 132507192074417)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16309313747))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 69827109511283)))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 70926621024313)))) (.fork (.fork (.fork (leaf 70926620893241) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905775456441))))) (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 139104664395965) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 2089087))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9408965512754617893054)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 116061638510497148659564608) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3326217))))) (.fork (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3211543))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3457315) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3309863))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3375405) (leaf 3391789)))) (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))))) (.fork (.fork (.fork (.fork (leaf 3522869) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3293509)))) (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3211601))) (.fork (.fork (leaf 3293521) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (.fork (leaf 3539285) (leaf 3178841)) (.fork (leaf 3359067) (leaf 3391835))) (.fork (.fork (leaf 3490139) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))))) (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (leaf 3457383)))) (.fork (.fork (.fork (leaf 3441003) (leaf 3539307)) (.fork (leaf 3178861) (leaf 3195245))) (.fork (.fork (leaf 3309933) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3211649) (leaf 67))) (.fork (.fork (leaf 195) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 12885426187))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 15033524320)) (.fork (leaf 105562780467216) (leaf 136349106503696))) (.fork (.fork (leaf 105563317338136) (leaf 116558433779736)) (.fork (leaf 136349643374616) (leaf 105563719991326)))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 105565196386356)) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 136351522422836) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))))) (.fork (.fork (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 123159530176596) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 125359358771296)) (.fork (leaf 136354475212896) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 3, 43] (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [17, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 5, 53] (by decide)),(m.upC 21 0 [17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 24, 20] (by decide)),(m.upC 28 1 [29, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 16 3 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩⟩,⟨⟨(m.bitC 39 4 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 44 1 (by decide))⟩⟩,⟨⟨(m.bitC 44 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 52 2 (by decide)),(m.bitC 52 5 (by decide))⟩,⟨(m.bitC 53 0 (by decide)),(m.bitC 53 1 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 63 1 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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

namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3
def res (_mask x y : Nat) : Nat := Replay.combine x y
theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := Replay.sound a b

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound (n:=n) ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

namespace ReplayFast

def child (s : Replay.Store) (b : Bool) : Replay.Store :=
  match s with
  | .tip v => .tip v
  | .fork a c => if b then c else a

theorem childGood {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) (b : Bool) :
    Replay.Good f (child s b) := by
  cases s with
  | tip v => exact h
  | fork a c =>
    cases b
    · intro i
      have e := h (2*i)
      simpa [child, Replay.get] using e
    · intro i
      have e := h (2*i+1)
      simpa [child, Replay.get, show (2*i+1)%2=1 by omega, show (2*i+1)/2=i by omega] using e

def lift : Nat → Replay.Store → Store4
  | 0,s => .tip (Replay.get s 0)
  | n+1,s => .node (lift n (child (child s false) false))
      (lift n (child (child s true) false)) (lift n (child (child s false) true))
      (lift n (child (child s true) true))

theorem lift_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (lift n s) := by
  induction n generalizing s with
  | zero => intro i; exact h 0
  | succ n ih =>
    have a := ih (childGood (childGood h false) false)
    have b := ih (childGood (childGood h true) false)
    have c := ih (childGood (childGood h false) true)
    have d := ih (childGood (childGood h true) true)
    intro i
    simp only [lift,get4]
    split <;> split <;> first | exact a _ | exact b _ | exact c _ | exact d _
end ReplayFast

namespace Packed012447
open ReplayFast
def s0 := lift 8 Cert012447.trie
theorem start {f : Nat → Bool} (c : Cert012447.Roots f) : Good4 f s0 :=
  lift_sound 8 (Replay.init c)
def p0 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2308376335611069441 3463285724962228738 36927326751769640971 2308376610455421953) (.seq (.w4 2886824972660902146 36963351150742093851 2308376885400437761 4039728885083802370) (.w4 36999388743719862315 2308377160194457601 2598594596513384578 37035406545756766267))) (.seq (.w4 2308377435139474433 3751516101122329218 37071444138868752459 2534700904349697) (.seq (.w4 2958864974521175426 37107466888573763675 2308377984916259841 4111804071316163362) (.w4 37143504481685749867 2308378259710280705 7390407007857936546 37179514312129134715)))) (.seq (.seq (.w4 2308378534795805697 1049356324708421330 37215538711101587595 9171864641752794113) (.seq (.w4 6976076254460904474 37251533560567971995 56579270976471065 8128997759069849114) (.w4 37287557959540424875 9171865191618707481 1787999027844746522 37323630737555079355))) (.seq (.w4 9171865466429509609 346847147088285466 37359648538927186123 56580095425642521) (.seq (.w4 1499699107586772122 37395686132039172315 56580370370658329 923238355285446298) (.w4 37431710531011625195 4380036287490687001 37447446726425054654 37467765716695531771))))) (.seq (.seq (.seq (.w4 6685879571406130073 7120242020086318170 37503771423970312459 6685879846397806169) (.seq (.w4 779138560378683666 37539795822674329883 6685880121329714073 1932095249359703386) (.w4 37575833416054751531 6685880396274731929 490943368603242330 37611851217957437755))) (.seq (.w4 6685880671068752793 6255569858215152858 37648128229457936715 56582294420064057) (.seq (.w4 1427641513565621370 37683915958435070299 56582569389719577 851180761264295546) (.w4 37719940357407523179 6685881495723442201 6066399707296301702 37755956166831260027)))) (.seq (.seq (.w4 6685881770904914841 5489938954994975110 37791972731919155595 56583393970491369) (.seq (.w4 6282521911879402214 37828015409750753691 56583669183938585 5706061159578075622) (.w4 37864039808723206571 56583944028291097 6678889256627078118 37900076027831534011))) (.seq (.w4 6685882870452194201 2499548802429354070 37936099876741464523 1416671581268869749) (.seq (.w4 5453869957092606326 37972124275713917403 1416671856113222261 6606791461701550966) (.w4 38008161868825903595 1416672131058238069 5165639580945088758 38044179670728589819)))))) (.seq (.seq (.seq (.seq (.w4 1416672405852258933 6318596269926122230 38080217264109011467 6028358699224664693) (.seq (.w4 5742135517624795638 38116241663081464347 6028358974069017205 6895057022233740278) (.w4 38152279256193450539 6028359249014033013 2337414199336894478 38188326057715319355))) (.seq (.w4 1416673505266369141 8101986538001139214 38224306475954225739 1416673780110721653) (.seq (.w4 7525525785699812622 38260344069066211931 6028360073483125365 8678482474680846094) (.w4 38296361871237333611 6028360348277148277 7237330593924383886 38332399464349319803)))) (.seq (.seq (.w4 6028360623222164085 8390216914161239694 38368423863053337227 1416674879639126645) (.seq (.w4 7813756161859913102 38404461456433758875 6028361173011532405 8966712850840946574) (.w4 38440475959801561771 6028361447646169717 1328607882822683726 38476548737285636795))) (.seq (.w4 1416675704012800629 3346185331514673614 38512592927467389643 6028361997385206389) (.seq (.w4 4499142020495707086 38548630520579375835 6028362272141478517 7021157811825280046) (.w4 38584599394214626027 38589387853337464141 5814208642293842506 38620680557371212539))))) (.seq (.seq (.seq (.w4 1957108760923869029 38059941223618986754 38656942242694054667 38661445997098696705) (.seq (.w4 2157506334393503166 38692718014355358491 9171875913803763689 37087212907256496210) (.w4 38728720423229473579 2308390356571127833 38744468026020465538 38764766812434481979))) (.seq (.w4 2308390631451131929 38780496823041527682 38800812101993644875 2547897117442969) (.seq (.w4 38816541013225375554 38836858491332871003 2308391181211143065 38852604994618523842) (.w4 38872858701049512811 2308391456091147161 38888633791639585986 38908899730083431291)))) (.seq (.seq (.w4 1416679002740097653 166679178988359562 38944896641533625227 6028365296204778101) (.seq (.w4 5931286702024688202 38980934234645611419 6028365571149793909 5354825949723361610) (.w4 39016995810803073963 2254349358272873705 2157276605203743678 39052980627323372475))) (.seq (.w4 37292354734093254805 3589379711426233278 39089055534928249803 6028366395345207925) (.seq (.w4 3012954143496997178 39125079934169138139 6028366670290225781 3832574091308436282) (.w4 39161114984392049643 6028366945115177589 3256148523379198374 39197139383632937979))))))) (.seq (.seq (.seq (.seq (.seq (.w4 6028367220060195445 4409070027988143014 39233175190031189003 9063793645946929949) (.seq (.w4 39248929664590037226 39269430282217473051 39255925822670521373 39285199185938090730) (.w4 39305465538815869995 39309969291217748245 7138500510284122438 39341263301020632123))) (.seq (.w4 39345998363185382561 5301031862319056146 39377272581710300235 7559592468144718621) (.seq (.w4 39392997985991133886 39413299383665050715 6505750431920294729 39239878072563811346) (.w4 39449581824475546731 5253750010455787365 39465096055805051758 39485610896316318843)))) (.seq (.seq (.w4 2695705694799414397 38006178609764385274 39521363236915135627 822208526880096829) (.seq (.w4 39537396160880576878 39557414984206664859 39562172794478529521 9128839138958509618) (.w4 39593681619341952171 39598201866453517157 1022341392873964534 39629482407194936507))) (.seq (.w4 642065364615432989 4282984494170784962 39665754400534185163 39670260009978840005) (.seq (.w4 8435274144830850198 39701496568734172379 4199909619982943453 39717303613546972178) (.w4 39737575670205793515 39742318153802466541 38222353316038182442 39773580071772243195))))) (.seq (.seq (.seq (.w4 39066778484393919741 38411504775267762854 39809872543310562571 39814376299560175409) (.seq (.w4 4400050802860625906 39845896188526216475 39850405369828623301 8840851823612788998) (.w4 39881689552619980075 39886434441418785045 6192459334021941462 39917959758931969339))) (.seq (.w4 3596428920999380797 508923407510670702 39953981548797248843 39958492585459977301) (.seq (.w4 38132003490658927326 39990017902895056219 39994521657261966685 977586321844210986) (.w4 40025810375552419179 4172890496164433757 37033397516871026034 40062055707793573243)))) (.seq (.seq (.w4 497953476768973745 40077560522554084926 40098103881820161419 7946907535382154697) (.seq (.w4 977587146484236982 40133888586822075803 3848632147593922141 38068957562652200390) (.w4 40170163262614816171 2695710919623967437 968294486527328906 40206178317581305275))) (.seq (.w4 40210696090462471109 40221685468804024982 40242221406329914827 40246725160547926265) (.seq (.w4 1869027331267234926 40277965363016254939 40165660644087696589 1869018535176324578) (.w4 40314279549787063787 38670465842680710081 4553186727957513714 40350294259590120955)))))) (.seq (.seq (.seq (.seq (.w4 40354812376364879225 38429523571857296390 40386318108862334475 7721729753001248269) (.seq (.w4 38402240977522540754 40422072714836723227 40012539354397018737 39203888995461106026) (.w4 40458133123089712683 40462899591662800205 1779219908717855370 40494409655806215739))) (.seq (.w4 40498928663785639593 6003606117359174554 40530207349243266635 5974334197137163853) (.seq (.w4 38969712054046166846 40566222127404566107 3848635446054372957 8192094677131739830) (.w4 40602496527921989227 678101585095313005 968583795549554062 40638523881834038907)))) (.seq (.seq (.w4 40480915366661604989 13820949426996486 40674570269103900299 40679074025287975629) (.seq (.w4 2977189779116802730 40710581063559300763 4533183690759736013 40726083266979696446) (.w4 40746341508895622827 40345808202558079165 39383979241944007374 40782636250328352443))) (.seq (.w4 7721732776701740613 38357181341771908090 40818399034433750731 4362047729554966221) (.seq (.w4 4156869411022441922 40854713360759539419 40859219382855009225 1391921679500708706) (.w4 40890490919386236651 6857042471119242989 38005926890402890742 40926755836393047803))))) (.seq (.seq (.seq (.w4 40931277526727919277 6561761306755337578 40962539513198036747 40967306598176540429) (.seq (.w4 38429528244817380250 40998579786368042779 40868227681218742045 5283035262250533558) (.w4 41034845047112222507 714133678556187677 7732709922981168946 41070625901965363003))) (.seq (.w4 7109245426394744637 38546620804343153658 41106911435162273611 41111422888075594061) (.seq (.w4 2121509148476443846 41142916111629698907 4839431764113624881 37249314662596362754) (.w4 41178977275417872235 8478340537836638173 7012127935296310326 41214983603378866043)))) (.seq (.seq (.w4 38670472714634660845 38294155136269698946 41250760474798213003 9000758642366220105) (.seq (.w4 41266511648882822206 41287064493101303707 3056007411194938133 1589825938505207318) (.w4 41322791680547637163 5064613117988438509 41338555430310134238 41358862531925002171))) (.seq (.w4 8577421101867206877 977341749306196858 41394890575008909259 1542798760897431501) (.seq (.w4 41410654324757774818 41431154665265973211 41435684532943865785 2121502001669735986) (.w4 41466947273576040427 2947922394357188589 38050916707221768046 41503238922584082427))))))))
def a0 : List (Nat × Nat) := [(4096,1106053),(4097,1138821),(4098,1204357),(4099,1335429),(4100,1204359),(4101,1335431),(4102,1204363),(4103,1335435),(4104,1335443),(4106,1409359877),(4107,4630683653),(4108,4630814725),(4109,9463472261),(4110,11074084997),(4112,11074117765),(4113,11074183301),(4114,13221666949),(4115,13221798021),(4118,1812127763),(4119,10134659219),(4120,10403094675),(4121,14161191059),(4122,10403111059),(4123,14161207443),(4124,12013756563),(4125,14161240211),(4126,2886000675),(4127,11208532131),(4128,11476967587),(4129,15235063971),(4130,11476983971),(4131,15235080355),(4132,15235113123),(4134,1761481),(4135,1892553),(4136,1646727),(4137,1892567),(4138,1761415),(4139,1892487),(4141,5436416069),(4142,5973286981),(4143,7047028805),(4144,5973352521),(4145,5436416009),(4146,5973286921),(4147,14027399365),(4148,14564270277),(4149,15638012101),(4150,13490495625),(4151,14564335817),(4152,15638077641),(4153,14027399305),(4154,15638143177),(4155,14564270217),(4156,15638012041),(4158,12175328519692063703050),(4159,1794253),(4160,1925325),(4161,1679499),(4162,1925339),(4163,1925259),(4165,1053962173398220938),(4166,5436448837),(4167,6241755205),(4168,5167947789),(4169,14027432133),(4170,14832771277),(4171,15906513101),(4172,14832738501),(4173,15906480325),(4174,13758931085),(4175,15906611405),(4176,14832738445),(4177,15906480269),(4179,663631),(4180,981902380739747986),(4181,14564384979),(4182,14967054551),(4183,16577667287),(4184,14564384919),(4185,14967038163),(4186,14430134423),(4187,14967038103),(4188,16577650839),(4189,14967087323),(4190,14832853203),(4191,14832853147),(4192,14967070931),(4193,14967070875),(4194,14698569883),(4195,1053968771944571042),(4196,7449927719),(4197,15638257891),(4198,16040927463),(4199,16577798375),(4200,15638257831),(4201,16040911075),(4202,15504007335),(4203,16577847527),(4204,16040911015),(4205,16577781927),(4206,16040960235),(4207,15906726059),(4208,16040943843),(4209,16040943787),(4210,15772442795),(4211,974965),(4212,1007733),(4213,958563),(4214,958547),(4216,1007735),(4217,974947),(4218,974931),(4219,974899),(4220,1007715),(4221,1007699),(4222,1007667),(4223,811091),(4224,811059),(4225,679987),(4226,2023669),(4227,2007267),(4228,2007251),(4229,2007219),(4230,2056439),(4231,2023651),(4232,2023635),(4233,2023603),(4234,2056419),(4235,2056403),(4236,1859795),(4237,1859763),(4238,1728691),(4239,9224480056518695862450),(4240,8389599349),(4241,8121131109),(4242,8121131093),(4243,8121131061),(4244,8389566565),(4245,8389566549),(4246,8389566517),(4247,7852564533),(4248,7852433461),(4249,16980582645),(4250,16712114405),(4251,16712114389),(4252,16712114357),(4253,16980549861),(4254,16980549845),(4255,16443547861),(4256,16443547829),(4257,16443416757),(4258,8523817079),(4259,8121147495),(4260,8121147479),(4261,8121147447),(4262,8523800663),(4263,17114800375),(4264,16712130791),(4265,16712130775),(4266,16712130743),(4267,17114783975),(4268,17114783959),(4269,17114783927),(4270,16577781943),(4271,16577650871),(4272,8523849851),(4273,8523833451),(4274,8523833435),(4275,17114833147),(4276,16980599019),(4277,16980599003),(4278,16980598971),(4279,17114816747),(4280,17114816731),(4281,17114816699),(4282,16846250171),(4283,16846119099),(4285,113643749955258444675719224),(4287,1080989263015518249),(4289,9003074083391570256036),(4290,102762974726248130400378900),(4291,56498437090246746967971531993240739860),(4293,9518673074317735018500),(4294,729663413244969092),(4296,73735),(4297,188423),(4298,319495),(4300,1122439),(4302,1171591),(4304,1237127),(4306,1368199),(4308,106507),(4310,352267),(4312,1155211),(4314,1171595),(4316,1269899),(4318,1400971),(4319,3691421747),(4320,3557187619),(4321,3557187603),(4322,12282405043),(4323,12550840499),(4324,12148170915),(4325,12148170899),(4326,12550856883),(4327,12282388643),(4328,12282388627),(4329,12550824099),(4330,12550824083),(4331,11953868503918762827780),(4332,11953940561512800755716),(4333,954875284611965060),(4334,1026932878649892996),(4335,1026937276964839556),(4336,12027736550504854519814),(4337,1035945575865450630),(4338,5839167571),(4339,6107603027),(4340,5704933395),(4341,14430150867),(4342,14698586323),(4343,14295916691),(4344,14698602707),(4345,14698569875),(4346,6913040483),(4347,7181475939),(4348,6778806307),(4349,15504023779),(4350,15772459235),(4351,15369789603),(4352,15772475619),(4353,15504007331),(4354,15772442787),(4356,3088693),(4360,1148553708491571334),(4363,2843685335725816476160513532927501785908805766),(4365,9335106465120168558730),(4367,7859128216003265249414),(4369,63475505413779754159603859),(4371,8449424028011037016198),(4372,3416373),(4374,3137845),(4375,3383679),(4376,93091826531819124884414500),(4377,113945538413550667857018916),(4379,20106967047813607907195515437937098772),(4380,9003056070092773687460),(4381,3481901),(4382,128452353101016640017170444),(4384,765079587489320091244063596561),(4386,14093889002891697963059),(4387,14462706768234515333126),(4388,75566940623002805772632227),(4390,15089589784578019606532),(4391,77380587633871627650638044),(4393,742796666782205765943887634437),(4394,111229993524735999197446192),(4395,73752924623210964919550116),(4397,9003074084491282948260),(4399,75566165751659821356507295),(4400,3449141),(4401,2531629),(4402,3547421),(4403,3137905),(4405,9187528013328978395270),(4406,762606125262424593148619759641),(4408,73753182891143744342794373),(4414,2596448046423811493518752115564569),(4416,8892380108149625569414),(4418,1121532110727348358),(4419,633900564749441773259370070150),(4421,6973680001814657015940),(4423,9003002018649833939091),(4425,8486479672137347178630),(4427,99740992295167176942657546),(4429,8892398122548403486858),(4431,3137913),(4432,3121529),(4433,3449209),(4435,9076653869361651769491),(4437,9408924974860212125866),(4439,855785096552431766),(4440,7010591510957521100953),(4443,14610298737421724516362),(4445,3121505),(4447,116561924366473),(4448,11953963092705345576964),(4449,3432801),(4452,9187334333803909234854),(4453,9408695262688423854246),(4454,77076031591943568214057129),(4455,67102393539577835217436817),(4456,3449173),(4457,77380661420849020926410911),(4459,1153058409375531192),(4460,9445854496201421291703),(4467,5192913425520880206776278069936262),(4469,14352044320389790793738),(4470,3219787),(4473,633900564749441778207172264070),(4477,2069018728835937435414068969127940),(4478,9187586568370605457513),(4479,9445881521099196842167),(4482,9187478466036227301529),(4484,9224435015575089766570),(4485,73753182904656193365156041),(4486,9445881521099935432894),(4488,732897077432204853901338640392),(4489,824254950418931865),(4490,9224444023324234539178),(4491,3219781),(4493,113643713061769197745012792),(4495,14093884498194371166270),(4500,9445881516151193166007),(4501,3416405),(4504,9187514495932489212038),(4505,9445881521098123100343),(4507,9445881518900375281854),(4508,9445881520549642723518),(4512,314474553411900087109570494520),(4519,633900564638729778120619368582),(4520,9187577554574280949943),(4522,3121521),(4523,3416445),(4524,3121461),(4525,9445881522748464283831),(4526,2531625),(4527,107598788793268476805160996),(4528,1148520721598988442),(4529,9003074086690508021956),(4530,113643749982281692982607928),(4532,9408668240540568248486),(4533,57430433512784046031290513),(4535,3088725),(4538,9224214310601817841818),(4540,77380661420849022000128175),(4541,9076870068535266418854),(4542,93091678957866535208001572),(4544,77380661420849020255322271),(4545,77380661420849020255264927),(4546,74355948497810652570837145),(4550,1121499123834675353),(4552,9445881518899301146783),(4555,1148518522441425049),(4556,3481897),(4557,3088681),(4558,77380661420849020725026975),(4560,9445854496201421283481),(4561,9224444023324234522794),(4562,9445881518899972260015),(4563,113945981302062516437450784),(4566,21103948896836493291947470900498268191),(4568,1026919682631073957),(4569,107598678076773038303895588),(4571,1117024664621449384),(4572,3088753),(4573,911162559226249511320072618031),(4575,113643749955258445145235509),(4577,10883732135772241838084),(4579,9187586561773334364313),(4580,762606126184779812882075762713),(4584,2150158270771005974104646843678724),(4585,930969599633477189230731395113),(4586,703177749821759101036231032849),(4587,9445854496202025263257),(4588,3416349),(4590,11363464596172608667668),(4591,77380440041904638659068073),(4592,3514721),(4593,84632813512171205171527700),(4596,9076640358562769789097),(4598,14093889002892771967038),(4599,102763085514801162939441172),(4600,93089501971846010205609989),(4601,93089501971846010809589765),(4602,115457101795697489913561150),(4604,945824880326280698561324105775),(4605,3547437),(4607,59156893081821415007425472583042367508)]
def s1 := carry4 8 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 8 (evenMask 3565) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

def p1 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 41507742676755418445 2202313151377966586 41538979443367364619 7946918528745752589) (.seq (.w4 38978971797436632754 41574980819442878491 39057785029499030941 41590811229124708386) (.w4 41611315967698815019 39057785306314719481 6588796717174245426 41647055870268950587))) (.seq (.w4 353850383413299261 41158446629606262638 41683111053325125707 8172099609614370893) (.seq (.w4 7687962685986440618 41719408337310861403 41723917110358050125 8120308525094013482) (.w4 41755416589486934123 41759946180285712493 38456301765316723278 41791445386480207995)))) (.seq (.seq (.w4 41687888860783330809 5372824611636265610 41827191471601764491 41832004323902769113) (.seq (.w4 1977081286823382070 41863529641764604059 3056011807221876205 1653140559710013118) (.w4 41899284181296498859 41904062467864807597 41915004981372388718 41935587785307736251))) (.seq (.w4 1614860475952270501 8948962541486080774 41971590333685975243 40471918336101599437) (.seq (.w4 5922254282898146810 42007332707928000731 3056012908773509437 38204356234968959510) (.w4 42043399504412690667 42048178755504180557 8255138337492189770 42079676722776262907))))) (.seq (.seq (.seq (.w4 1795005560953503981 41869986577295231234 42115436964067035403 2722747358941810269) (.seq (.w4 7480519888783427858 42151461362725964059 42039172380486813073 8786584946321801814) (.w4 42187532147334203691 2182315955254988333 38429537590737503530 42223795348807239995))) (.seq (.w4 38184091651384542369 38204058954525196406 42259819953940220235 2839842048787106125) (.seq (.w4 38276408468902380606 42295618538619685211 6217542046024222653 157942047474320482) (.w4 42331907578177145195 42336411332400925037 5814193043190713594 42367667132504885627)))) (.seq (.seq (.w4 42030166830469089905 37934131804852077194 42403931774597089675 42156267895260974829) (.seq (.w4 38969971195301989482 42439678547058641307 42444498548182763253 4319275937193410734) (.w4 42475747542615869867 4893485129960016301 42491762464409914694 42511761636026632635))) (.seq (.w4 6568824466206097637 8786579448784636354 42548047373141690827 42552585764034315449) (.seq (.w4 3670758415492056638 42584097953946946011 42588614833653172677 6408917164682511154) (.w4 42619821089054935531 42624643905829489133 42635621328845933726 42656169223469550075)))))) (.seq (.seq (.seq (.seq (.w4 42570600987033864485 7363710934575892994 42691888853579614731 42696702049580763661) (.seq (.w4 38645391858105974854 42727929470350674459 42732731121415244317 42743667312856796734) (.w4 42764256438866561579 42768760193415399981 38267412402232232790 42800001699613395515))) (.seq (.w4 1903097451502636769 8165336206373964354 42836014143426939467 42840818337113196797) (.seq (.w4 6535049977539741886 42872024042591898203 6757978399342086749 42887816517082038802) (.w4 42908095237169760875 6514784292500163181 42923840160142344654 42944097714986175099)))) (.seq (.seq (.w4 42948905552602467325 7363701382585388374 42980405652436961931 8478354281778646573) (.seq (.w4 3598695598799080082 43016188433821485723 43020963696695069341 43031964209478766398) (.w4 43052489014131706539 42939899180026186413 3076287112999226034 43088235788661574331))) (.seq (.w4 43093021840080898045 2445502377387508478 43124262592804178635 7946930623002969033) (.seq (.w4 284021877648540554 43160281081917360859 43165079986007458365 3472579278641447342) (.w4 43196328982946663147 38184099073017266573 43176339294626138866 43232603108505963259))))) (.seq (.seq (.seq (.w4 43237138129830562557 977287667187073942 43268370427918043915 2713748957638707941) (.seq (.w4 43284134315105864466 43304395170489977627 6685924103912949949 43320419916811469402) (.w4 43340436199421659947 5271794093785350525 6192481874211639134 43376750661031578427))) (.seq (.w4 5271794370901444901 38231384086285272438 43412463898483903307 43417283489276626145) (.seq (.w4 2004142054781633346 43448519704168254299 7595652326300076893 43464280361795469778) (.w4 43484804685382175595 39373051573749697389 284058642589550526 43520820219732446075)))) (.seq (.seq (.w4 43336219520603016061 38483590956826103546 43556881179338230667 4028802245749114189) (.seq (.w4 3445586130763648762 43592897192391232411 43597428848716958577 42978178849460600858) (.w4 43628677570862664619 43633457918817618861 43644388337894949398 43664983236282043323))) (.seq (.w4 42066205523268355681 4319238278991449158 43700711935519116235 7001179099439563301) (.seq (.w4 4318972746935437182 43736740732624063451 39300995901818667189 4319255665023256446) (.w4 43772769531502676971 1281608122434864069 4318970273038468990 43808798328551001083))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83650896432219349 4319255733746927486 43844827125574683659 40291788644473914829) (.seq (.w4 4319262605696698238 43880887121189948443 43885661422114065437 4598509215937333118) (.w4 43916913444589292587 43921690494159814957 6075683502805631574 43952889739930127419))) (.seq (.w4 6379684277017381313 38789555012450009970 43989206125634538571 2812833647011562305) (.seq (.w4 38735518688871334722 44025234510162578523 3101064298046423281 38699459105528890150) (.w4 44061262345274543211 39625257550870234337 39005976627795346158 44097282964781681787)))) (.seq (.seq (.w4 40120653784762042237 38465570923353081194 44133318154747268235 41705921128464926725) (.seq (.w4 38213364327700644442 44169335407045659803 41129460651038361789 2085464614875579018) (.w4 44205118943915035819 2065237755943453589 3094028008058391006 44241158186688728251))) (.seq (.w4 44245952140842631889 8570406804210451518 44277158396407467211 44281981212720630917) (.seq (.w4 7705714026489971934 44313235571940150491 7991975690611983069 1400914516586136382) (.w4 44349211592403078379 44354039356656992505 7057175476626654014 44385279969481870587))))) (.seq (.seq (.seq (.w4 37454525002529112669 6553076195889381470 44421275231691885835 43687507163569474505) (.seq (.w4 36907332255529975834 44457565714503585051 43687507438446332873 284060085755200378) (.w4 44493598496960695595 6776005167316484889 38861900747285333886 44529636983765617979))) (.seq (.w4 44534184716137137089 38753814631108461418 44565662413241339211 42300399577829494093) (.seq (.w4 38285440544741917482 44601400664519232859 44606242861911657381 39897702548185694242) (.w4 44637460660269239659 44642271933759245677 7886121894396444938 44673748117400735099)))) (.seq (.seq (.w4 6217560185824350053 221017318846498602 44709546497911442827 43777581355098181477) (.seq (.w4 37654887806089970366 44745551861567344027 1957155490250378225 39132068483869590526) (.w4 44781841242589384107 44786388221338338229 1103383990077636902 44817860281823284667))) (.seq (.w4 44822417293669319229 44833349222389400326 44853669861560307147 44453122396860450661) (.seq (.w4 3940991985454549206 44889686772243647963 44894475437444697045 7732999300922101038) (.w4 44925690280502513131 43471338230098168913 959609581895289926 44962026113560890875)))))) (.seq (.seq (.seq (.seq (.w4 38184112542414294525 37681961218354331990 44998003510623227403 2146308598682373645) (.seq (.w4 37591851704974705130 45034087968443878939 39985552943153415013 6562088342984197554) (.w4 45070111817483308587 45074620796583038233 39123103753270346462 45106083854768295483))) (.seq (.w4 43984749959691109321 8597404212769210814 45142129898267758155 45146678940351614409) (.seq (.w4 13844795347583518 45177881757907832411 5028613732596730957 45193669422034600410) (.w4 45214231680604327531 6154513916328414765 38645455629927203558 45250217734550212219)))) (.seq (.seq (.w4 45254766156183260797 5553283675733233402 45286263915009429131 41498764339498451789) (.seq (.w4 44320269543018480834 45322275671998877339 42165297359544929949 7030155940503372482) (.w4 45358053505681739435 45227745383272415421 2616914659741942454 45394058731779673787))) (.seq (.w4 45398882443703109705 1463722400398854602 45430073372731133643 2290427083300276153) (.seq (.w4 1067413398493202782 45466152470142144219 8172128473866044805 7894879573279375550) (.w4 45502135087823736555 45506969659340246765 37735995411662769762 45538445155643313915))))) (.seq (.seq (.seq (.w4 9099870546586521341 7048153159156255818 45574223742957145867 45579027801008506017) (.seq (.w4 2706732802554856210 45610237492318588699 43966739409386884893 5904233631128109162) (.w4 45646579444319670059 45651085945191288621 42653629748937114190 45682582263227371323))) (.seq (.w4 41345644978459379857 38050980479141564226 45718640334517981003 45723144090774949709) (.seq (.w4 37204581238445066698 45754616355226799963 8712562627886468957 37997219239630358806) (.w4 45790698478542933867 45795202234941460277 5553287798933294842 45826669622074691451)))) (.seq (.seq (.w4 45831231306835185449 5553288073813298938 45862698419095752587 4100877434066567289) (.seq (.w4 45878206326232730314 45898481406518644635 45903289450434397517 38915940506921747782) (.w4 45934814765766561707 4199957176067558217 6129749650756748166 45970557552673574843))) (.seq (.w4 45975347593934556001 40753409842087871266 46006872911878705099 44146886420136742861) (.seq (.w4 46022334227420168698 46042861645654544347 5902318659466186717 46058336704881643490) (.w4 46078930643569496043 4452159854263160813 112941579390290938 46114927758269894651))))))))
def a1 : List (Nat × Nat) := [(4610,8707655931444491026469),(4612,14646867926808990367748),(4614,9076653869361651851427),(4617,14647174208971610849286),(4621,2150187984959095415146879740100614),(4622,3514649),(4624,93091568025197764837482537),(4625,3547445),(4631,113945095673674101466382372),(4637,314473344153732810186552557604),(4639,930969599854851628914128125993),(4640,9187586568368457326681),(4643,693263348474051190930704334865),(4645,115457138711699237221294111),(4646,3481969),(4648,3514653),(4656,9445746397715199426649),(4657,77380440041904638390632601),(4660,38388007003771790615347256),(4661,113643713061769197744750617),(4663,841837009925962532695685963801),(4666,113643749955258444943917097),(4669,113643749955258443870175257),(4671,114852675801898521180602428),(4673,2531601),(4674,3121437),(4675,74355948497810652570968227),(4676,3514709),(4679,89466672332408328712167460),(4682,3416365),(4683,3449129),(4684,114852675792889672121491516),(4687,1121500773102297238),(4688,7859114700806403817619),(4689,75566940623001154357518483),(4692,113643749955255696164847671),(4693,3481873),(4694,9445872513349313814681),(4695,3449113),(4697,73752334138229629111271577),(4701,7627027848889832914620966047555604),(4703,732897076989482996132577878024),(4705,113643749982281691975581737),(4706,11363730310749848248356),(4707,11363748325148357730340),(4708,3547417),(4711,1121499123834806441),(4714,4990069521536856171857990200377408),(4716,9335137996365948010660),(4719,76473192162264419893248064),(4721,1062977070777794724),(4722,3416421),(4727,113945538557683450266664980),(4729,8707908163812298399877),(4735,5780773966938381139981144546517012),(4741,21103948891878990036001824937462702100),(4750,20771662138202652494421454812292161556),(4753,20106967047813607907177487843408920596),(4755,2576175541550285536121798651093017),(4762,990910679573102740),(4764,68010047175525681025196180),(4766,13872528070709319761976),(4769,1135032458007126061),(4770,115457138711697588155301919),(4773,21270183535851543029125133690326188080),(4783,21270102383928393994495216694694584356),(4786,3481957),(4787,2576175541247316044802214546710564),(4788,74355948497810652570787987),(4789,9076653869361651949734),(4791,864780198695960640),(4793,9224471046570997596338),(4794,9003024538846994047123),(4795,2596448044913134018995615951069220),(4798,619044377583684030783429165218),(4803,475424289677585062720889675807),(4807,42208120919988086376245113439707840576),(4808,115154169085255719095402508),(4810,986377388634980484),(4812,7084333412766332624941),(4813,125733008043305150890836000),(4816,115759370031484460199510048),(4817,115154907121677145612156960),(4818,114852675801898520173576237),(4819,9187586568371679199321),(4821,977367990759776402),(4822,106393478589529442245902368),(4824,14352026303792258023430),(4826,14020102025498287898684),(4830,8449473576404306247744),(4832,9003074083391570256009),(4834,314474553374844451781232271385),(4835,20771398469353080564548401837539147782),(4836,930969599633477189230060306473),(4838,1008922872884437017),(4839,115154907229776732419326008),(4847,2676394348728504299584816904928256419971801119),(4848,75264118750671255043620928),(4849,871548477895258300936769232925),(4851,76775017775288206450999360),(4853,76775054691296551030210624),(4854,76775645059171100843688000),(4855,76775608143164955287732288),(4856,72544367774513753176260672),(4858,9187591047779365994560),(4859,9408951976663880613952),(4860,8486466154190699806784),(4861,72543814259587258091307072),(4862,67708074128178487640703040),(4863,72846377845961731725115456),(4864,75264229485190990074527808),(4865,76775054691296552506884160),(4866,5192913426427427006537460542914624),(4867,69521241474141451505942592),(4868,42540346781867050653911262252336463936),(4869,5192913426427427047065458605867072),(4870,5192913425520474279313719084236864),(4873,72846377778395641143148608),(4875,75264118750682802532958272),(4877,114852675792889671383162940),(4879,111225898279995991528939561),(4880,918828892453707908),(4881,981871590655615122),(4882,1035923583082487970),(4883,1053937981860438178),(4884,900812294652502148),(4885,963857191877664914),(4886,900812294115631236),(4887,774704907479523460),(4888,10994736881380318601250),(4889,10256777044239291965458),(4890,9740205143287027277828),(4891,10847144912193109418018),(4892,8707894651364685717637),(4893,8302025745497937371295),(4894,7748474771509773238419),(4895,12396644407632368042000),(4896,13872528070709319491637),(4897,9408668240540568248489),(4898,8523251547150365376681),(4899,38388007003769042037604408),(4900,113643749955258444675457049),(4902,113643749955258445145579605),(4903,75566940600484258081317011),(4904,943349000026285949385573859364),(4905,2576165636215955334359151450259487),(4906,15053002578593220984838),(4907,15053020595190753755146),(4908,126941712560545388294848554),(4909,130568490019389275818967082),(4911,124826092304153396034289690),(4913,128451984121095870547787811),(4915,128452722261108885795127334),(4917,129661795582611912733114394),(4919,126035018123768025208995866),(4920,3449189),(4921,3219821),(4923,14499293974219313954820),(4925,14499618272979467206666),(4927,3252549),(4928,3318097),(4930,14942340130748496445450),(4931,3350793),(4932,8634058123377909129280),(4933,8634058123377909063744),(4934,8634058123377908949056),(4935,8634058123377909194816),(4936,8634058123377909030976),(4937,8634058123377909260352),(4938,1053962173263904832),(4939,923326993851793540),(4940,1058434982672908420),(4943,864786796571123776),(4946,864786795631599680),(4948,9445881522748665929948),(4950,1153058409173934249),(4951,1117024656030474281),(4953,990910679572979859),(4957,619042866205030569762484469824),(4959,13872523567110296084521),(4960,76473561160205087243010212),(4962,73751153519580715926364293),(4963,8449599696438547349637),(4964,9003074083390563582116),(4966,5071211541165059919798140304507026),(4967,8892393618947299418276),(4968,8486466154190700077120),(4969,9003074085041038721187),(4970,75566940623001157109473458),(4971,75566940623001156841021618),(4973,116562259910788),(4974,73752924596187168736125076),(4979,77078097771412606093090966),(4980,73753035317191154666643620),(4982,72846525419916520425021504),(4983,70729687583831823681282112),(4985,623994324093539935444117012612),(4986,9408965508355497320607),(4988,37389040551809175078463514919673446464),(4990,114854926309179112836309021),(4992,4746633558525917893420668329123904),(4994,9224471039423232532658),(4996,9224471039423098011799),(4997,73752924596188818204934349),(5000,73753035317191154599231625),(5002,57430765657768960929816729),(5003,2449703),(5005,9408969993261413343296),(5007,2843685335725816476160513532846421597440073792),(5008,74356870862036485904154783),(5009,1067448780742549666),(5010,73753035317191153861034117),(5011,9003074083389556687011),(5013,340323411784800642948588342326060137889856),(5015,75264118786713798575177792),(5018,12544200349672429617172),(5019,5071206583964441437601330862899346),(5020,114852675792886373586272307),(5021,9445881518900173586619),(5024,8458052034620401635939982491549716),(5027,2793781),(5028,7626485628130126933112847583453240),(5030,8539181677871301963964439962353684),(5032,21270102396309607665213329361005330473),(5033,114852675801898519099834397),(5034,881448370804924729788666847273),(5035,881451091183166767883662762025),(5036,3121509),(5038,732891937394502131079184588817),(5039,113643749955250748094087193),(5041,8458052039456695282268651158675492),(5043,742796666782169733297973993489),(5044,73752777022234579059286164),(5045,117269346678348833654112280),(5046,911162558709718157058575302673),(5047,762606126775075623240781414445),(5048,345768427710346268531661363632430638121024),(5049,126941933989035964405481532),(5050,74357461157846294518325398),(5052,8523251546600273993878),(5053,8523251546600273993751),(5054,67708074141689286522814528),(5056,864793944805900352),(5057,4990042272347110940979743367118998),(5058,8892344068356012769296),(5059,703177749821759101036231032837),(5061,542281212712432868603473330323),(5062,9076653868811560337447),(5064,119687677986969402600693770),(5065,981871590655615127),(5069,2454463747326589364769172907917337),(5070,157906306158329486643523291847692111790100),(5073,1866130253267584916259937389330452),(5077,8458052039456695282266451933954068),(5078,1053939631127879847),(5080,1107989974220161159),(5087,2454429081378453530254517612085273),(5091,20106967028006567758357366946683715609),(5092,9335043410327137452180),(5093,2924853),(5094,93393799696301145501483044),(5095,1153061708312830135),(5096,62479963100998195084183232944252821540),(5097,69956870577288346869267147658329759780),(5100,230500003259192140777320868355440296540732386743492644),(5102,93091568025198314593165331),(5103,693273020434118520415205924886),(5105,14352026305442062385161),(5117,73752777022235678772707476),(5118,21270183533374755923923060269781458985),(5119,113945981374128907642273840)]
def s2 := carry4 8 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 8 (evenMask 3565) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

def p2 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 43777592073250425841 39105107221885619194 46150924946837229579 7964968113535731253) (.seq (.w4 5093910535199395058 46186696045956845595 44480154164862914429 39185835289746476614) (.w4 46222748548931932203 44002772881749838665 5859534841362399598 46258785525836173371))) (.seq (.w4 272820774443418297 43842611524118922202 46295042744130883659 46299609241526994761) (.seq (.w4 39384332048060532310 46331134556826652763 46335638313425979637 5553291922133356282) (.w4 46367101577390608491 41345650198813362793 6561747563176660642 46403192700806516859)))) (.seq (.seq (.w4 46407696457223914901 46400647591258636982 46439159993623269515 46443725528635821653) (.seq (.w4 44500406862391165466 46475235797209600155 46479754598755356829 8867590572396643602) (.w4 46511279916430020779 45903294123598417865 39384333697340539198 46547267071692132539))) (.seq (.w4 46551812744819769373 46562736083605275214 46583276214780317899 40949335082779037901) (.seq (.w4 833235357627452714 46619367131785089243 46227554118993727709 39384334521980569262) (.w4 46655396068664168683 46659899957887914221 45761431869217180950 46691121810694623483))))) (.seq (.seq (.seq (.w4 46695929029891739901 815496592945464278 46727151706922701067 41228559359591320125) (.seq (.w4 37168564329954296710 46763408930053968155 45939324844777410033 46779204771798470946) (.w4 46799512491521102123 40426919175755942005 2427797354178302258 46835541563532792123))) (.seq (.w4 46840045319674417469 39384336171260594330 46871534903535751499 5902324982093709629) (.seq (.w4 46887316520348569938 46907303872215273819 46912103463304057181 46734173998213365810) (.w4 46943315558086627691 46948132533314539885 39113796731047658062 46979586316148298107)))) (.seq (.seq (.w4 9063852744602571133 6291887208862205102 47015398575858405771 47020190679046050189) (.seq (.w4 44428074802796708478 47051696412107624859 47056219749097427357 8228412783525235158) (.w4 47087684321040028075 38184128758036581225 42293343359379328770 47123696762643698107))) (.seq (.w4 47128277892469098785 47139223224221306050 47159803210511831499 42525599348397707193) (.seq (.w4 40753135376566993102 47195832284475445723 2182354163269390813 38474611795331780450) (.w4 47231800058354225643 42894895069611184621 2706700504497261290 47267530748209549819)))))) (.seq (.seq (.seq (.seq (.w4 47272394182307873777 37735716891726332754 47303919497787363851 41841053304603559797) (.seq (.w4 5904546648443194566 47339608136058819099 47344452324106699889 47355383980439242506) (.w4 47375977641776140843 46254581489053469809 3076304499278481326 47411712456678593083))) (.seq (.w4 43219155617169278765 37159562353419632674 47448035787845292619 39985571359518638477) (.seq (.w4 1779255024777298354 47484064857276961371 8658532627004525773 47499502741936291994) (.w4 47520015795270341227 47452540091456311917 6733242446277132746 47556057788880409211)))) (.seq (.seq (.w4 47560626755753741129 112943847219020674 47592071879516115595 6505812829185788921) (.seq (.w4 5201669890350385714 47628110022883562139 47632684901274502493 38303171131990754114) (.w4 47664139850696774315 47668713971224694057 734426095992834886 47699889852800717499))) (.seq (.w4 47704743043336503597 7138534664352711234 47735973006927876811 46119476249220091833) (.seq (.w4 6102711491703475462 47771946622209118939 41345660920955949725 112954567469974546) (.w4 47808326506854896363 1371710901397508845 47823752500557529098 47844036993058231035))))) (.seq (.seq (.seq (.w4 6154533980208386813 47860097888207900470 47880312426664710923 39030811537409574061) (.seq (.w4 39240181332107477298 47916413722512479003 4875512238009242397 37871104775013925174) (.w4 47952385688228483883 3425353433440076941 311114325474280130 47988440871416255291))) (.seq (.w4 2984000944209153101 44599164653290801418 48024429264016397131 858302192876257917) (.seq (.w4 37051183286146960522 48060446241287459675 41291619922420712665 3895980453501209282) (.w4 48096524788886557547 3956779288428826465 48112016136952760310 48132588151608333179)))) (.seq (.seq (.w4 48137091908094939289 671372883738381614 48168284002704839563 2146332788298353781) (.seq (.w4 7651983367368215274 48204291086536561563 41399707413278099117 8327523242756410666) (.w4 48240675369576977323 9099891162966918089 37132547077895508914 48276618267499582395))) (.seq (.w4 47416517067515120709 37871102438572688854 48312733513145799627 48317237267869222721) (.seq (.w4 1824014150329568042 48348422767708885979 45461955378419094493 38267400788965737054) (.w4 48384428818104472555 9099892261846273009 48400214558564565358 48420497198022808571))))))) (.seq (.seq (.seq (.seq (.seq (.w4 43219163313775858685 48436505314230943886 48456849801217201163 48461353554913022989) (.seq (.w4 48472607228775252326 48492575339188474907 4199976691960665117 38267456108152882082) (.w4 48528819846426809387 43984776074960852013 37762974197369164850 48564612383810671675))) (.seq (.w4 48569440770603635773 38789874214687884098 48600920800272471115 48605469843058349109) (.seq (.w4 48616693554679267474 48636995160256959579 48641498912469028233 48652721320908177730) (.w4 48673024232539706475 48677527984481260653 1058717361217864082 48709053304225813627)))) (.seq (.seq (.w4 48713557058757872913 38276464956687663494 48745082376404227211 48749586129998337165) (.seq (.w4 48760807162215547102 48781026785913623707 48785615202272695453 48796523079459032670) (.w4 48817138183745721515 48821644274454759085 40537272794267650358 48853165881255154875))) (.seq (.w4 45894304789049922749 38970020398822741186 48889117781181748427 48893702417787671757) (.seq (.w4 48589709477766120154 48924888261689758939 48929731490151664381 38789555425056277162) (.w4 48961179154795091179 48965760562050650721 38970021223462734634 48997205340476036347))))) (.seq (.seq (.seq (.w4 7109305899525362941 6138747847938278130 49033314951337497867 49037818705848567909) (.seq (.w4 1058720110017905878 49068980016432436507 49073847777088507257 5372849625949421942) (.w4 49105010668879369515 43831658083836515093 38429236737271026994 49141034105467196731))) (.seq (.w4 4443176020265946129 2436822420633310530 49177340254610412875 9099898307422195369) (.seq (.w4 7156595104997594450 49213126471567168859 49217964065343423917 37366741680278880462) (.w4 49249397848652535147 4145939269499508021 37069504379752437106 49285518454499202427)))) (.seq (.seq (.w4 49290022209141345637 6246868804908761702 49321546701835228555 660153707674734517) (.seq (.w4 8858956863663639750 49357230252529702299 49362080352939282045 49372996613618683522) (.w4 49393540799405381035 49398109421969888685 43987034506913532894 49429264481949734331))) (.seq (.w4 49434138494369551805 38267463255032987690 49465663814382015947 43777617638954653133) (.seq (.w4 49175181827404355026 49501692883558356443 49506196637857633757 49517426330747950382) (.w4 49537669525226542571 49542225711778256365 49553174821023384914 49573751027234657787)))))) (.seq (.seq (.seq (.seq (.w4 49578254781564343805 47679987575757340714 49609765602175637003 7379526550751544525) (.seq (.w4 39177191754161870354 49645729459291182619 49650312927463101981 49661569281500791326) (.w4 49681744374946485803 7721800672191730997 39195206702431360562 49717769804744644155))) (.seq (.w4 49722371071263135293 49733629624321968854 49753576362977941067 49758400143827948097) (.seq (.w4 38537681706595257046 49789837706708276827 49794429213338261085 8435622072130865086) (.w4 49825954530563085931 49830458284799970481 3652799542743402354 49861983605175244411)))) (.seq (.seq (.w4 43156123912002360957 2671015098856658562 49897638705784575627 49902516428947609229) (.seq (.w4 148999582409166434 49933687568892843675 8577486525552135313 49949431733590840994) (.w4 49970070820726920875 49974574574588417709 38024272998355059666 50005768664996009659))) (.seq (.w4 2722807556998452925 50021825915630016194 50042128961893979851 50046632719019675517) (.seq (.w4 45175989756379419386 50078111101269202651 50082661788532102877 6625177220967959486) (.w4 50113838906982160107 50118690862127666925 39636562764473697146 50150151309283710715))))) (.seq (.seq (.seq (.w4 50154719934234777341 50165662721113999634 50186245251854915339 1434779438272501517) (.seq (.w4 8183423516678182674 50222255013938485019 50226778075672366817 50237723270093606058) (.w4 50258207601155266347 43777623686272276269 50274016293502736178 50294332467726407483))) (.seq (.w4 50298836219526928189 37907181881963462954 50330361539551450955 7181373664331061069) (.seq (.w4 50345809317559424850 50366040486129588059 50370894365397374813 38168391210110960178) (.w4 50402399136629020523 50208765053753382765 50417804376877717362 50438377974600456059)))) (.seq (.seq (.w4 50442952507024234365 50454211062301328778 50474477824773871499 50478981581727618957) (.seq (.w4 50490217181895069062 50510415639994324891 50515010651275679645 38159385110376221350) (.w4 50546441619516839851 50551039725605225677 50561979488345671842 50582565042720495547))) (.seq (.w4 7379533969573042109 38114349663862544322 50618500038192682955 1434782736807385037) (.seq (.w4 8183426815238232018 50654623184409221083 40327869396065998813 39078120533879820262) (.w4 50690548629983352811 2722812782450577121 50706376838601398258 50726317804821305339))))))))
def a2 : List (Nat × Nat) := [(5121,569520428155474554019298459712),(5122,9003024538847128756372),(5123,67708074128166390731038784),(5124,21270224098194869663527344285120135200),(5127,8892398122548403372096),(5128,7822284213569234116629),(5129,70730462477701605347557440),(5130,9003074086690508021924),(5131,77380144799411771630944401),(5133,1004389588523999378),(5136,102762974726246479992086548),(5137,9003002020299101733012),(5138,40546119353074706580853840490217390144),(5147,2596448046423368807693628798836761),(5148,8117540287063461625989),(5153,42374172878652304877410786190250262687),(5154,41211057817521296185279107118002389151),(5155,8449599696438547857556),(5157,5010339549018592841123147524653120),(5161,475425498345114246918972670016),(5164,41211057874467142713584336008948023462),(5170,21270102361630359943509580625280811044),(5172,9113592397903390883904),(5173,74355948493304303560417433),(5178,8458081755156015618140389150990372),(5182,40878487238858387373633519526671016000),(5185,9076811512393053233302),(5186,9445881518900173562015),(5187,77380144857964064949010577),(5209,784732760659667171541450109188838595098337795937207926790),(5213,2596448046424217506539807141437481),(5214,9003002020299303198868),(5216,1067471873238474900),(5218,604183958513326215170582937748),(5221,8449599695888791576724),(5225,41543263515842573243660900563479273536),(5227,1013430326977323167),(5228,114852675792881974801563677),(5229,5071211541165059883757246979539008),(5230,2302225),(5231,1053937981860438163),(5235,224513691593834395961071038389948960235326544170786852),(5236,73752444949314405024301189),(5237,8707908163812567097508),(5240,2596457950247058423916040372527140),(5242,7932955736791659724953),(5243,75566940623006105582846130),(5244,74357940975879485113458866),(5245,8449599696438547783828),(5246,89466672116231148082069512),(5247,732891937394529156525843619878),(5249,11068532865973856010251),(5251,9445746396066469249184),(5252,911162559226249511320072609837),(5254,15348267596606083891256),(5255,732910979747089031559324737577),(5259,49186628737659460854689736966453641252),(5260,89466672332403930195853320),(5261,37783396483962746219896873),(5262,881448370989392170525762363433),(5263,77379554481080115716628625),(5264,9445872510601273245883),(5267,41543364945228100240852990099000098971),(5268,1053968771944571051),(5269,7010591510958125162646),(5274,1117015867454554264),(5276,1040454673789255832),(5277,126459139874987),(5278,14093884491595690401823),(5279,8338770590665444458659),(5281,93091568025198314593296419),(5282,762589200153362520552964857881),(5283,954875284611965093),(5284,67708074128176838373261376),(5285,762606126775075623240781414441),(5289,104465954168967),(5291,9445854489602204033205),(5293,9335106465120168443968),(5295,9335106467319728570432),(5297,114852565098913880487985212),(5299,7859177766045399294016),(5300,73752924578172770226610324),(5301,69521536640061029368250432),(5303,75264524651110567936835648),(5304,9445854479156843569305),(5305,13909115278344526790676),(5308,314473344153764338132991680532),(5310,954862087519273109),(5312,742798179710399243252643733516),(5313,77380661420849021329064111),(5315,348491517940625593842510237270364497428544),(5316,21270224100671354205007912149505785888),(5317,995412079304810628),(5320,316949223900293706456066531369),(5321,77380144848958513820860591),(5322,1076455979728822434),(5324,2069053393575110615400784131571716),(5325,742782159229612500528604094481),(5326,742782159192719012381184991249),(5327,42540346794248869562586171650968961088),(5328,1053937981860438181),(5329,86140576883063689547841596),(5331,1117024664284897321),(5332,7084234306636025864233),(5333,7084333412766332624937),(5335,9002984002601855787141),(5336,762607638485752462089067405337),(5339,21270183535853054370894114311654309944),(5340,1148522370866495623),(5343,19275996696640531701647436058896711716),(5345,58034416784720297865543744),(5346,9408663735841429250217),(5347,77380661420849020523757727),(5349,73752924596188818204934345),(5350,626471412803021125915298644169),(5351,9335178532061531906218),(5352,77380661420849020926648510),(5353,9076640358012477055129),(5360,862819503982794721343383083505692023457813656863107441341452147277888),(5361,77380587606841782139723963),(5365,2854842514803349987891476361053286767290007616),(5369,93091014622876103306788909),(5370,93090424327065744601137177),(5371,77380661420849020926386335),(5372,70428415458704690858999872),(5376,633902378359595173931398914214),(5384,191585238078513180160175920982565480558276382936842304),(5386,93090424327065744601137181),(5389,340323245631296214750212871232480861323435),(5394,1148553157460549767),(5395,157906306158329486643523291847692111740940),(5433,42540427931314016234691250341746294848),(5435,1107986675685277831),(5438,42540346794248869894456413897645826112),(5440,5192923331459230497397734489923648),(5441,75566645439072129009541295),(5447,2182462990107825437253113878431924666720129493437560389668),(5449,9076793500193768792214),(5451,703177749821759099386695155729),(5454,9445854496202495295671),(5462,5071211539652463641596323840606358),(5531,7068240969871648325034835599606959100733926203865063175488867132051365917),(5574,461367705490478404809650677517418155081732136585302238253787847450105585603026973),(5578,12756603405946118902377294202330448456936019438907036947103808),(5624,474341621966344546546245999832354725062895219826834875089887223967329478429188125),(5631,42276724897967475203192058914689686298141694840262143701390388083307352859803961163563012)]
def s3 := carry4 8 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 8 (evenMask 3565) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

def p3 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50731185082178230269 2779108087033626694 50762710399831398411 37787840030917267325) (.seq (.w4 45175995253979502610 50798687041690425371 50803243226469521437 6625182718568041406) (.w4 50834414847403382827 50839272300065085485 41636166496626279290 50870730960556677179))) (.seq (.w4 41345684561179971357 8435630318531008578 50906500822589397067 50911330444594907389) (.seq (.w4 8291510251374395582 50942855759781845083 570094081940936797 50958240730240145506) (.w4 50978496706541410411 8577494494521609973 5949644148862507122 51014913903562479739)))) (.seq (.seq (.w4 50974381663614425213 2130591939732330626 51050837905864022155 858325285519251541) (.seq (.w4 158009049473767570 51086866153129269403 8928776092647162109 51102633270132496546) (.w4 51122955835606718635 50244799348604688557 51138439209890483810 51158663369074038971))) (.seq (.w4 51163533947887681789 8435632517571022638 51194719103726803147 51199563019072067789) (.seq (.w4 51210739040088100786 51230738830180112603 8577496418296813789 51246468426349041890) (.w4 51266771750369777899 8352316711790467309 51282557078034340082 51303091436935862523))))) (.seq (.seq (.seq (.w4 51181549443267451133 37853146383075137794 51338823090939517195 51343679306563606797) (.seq (.w4 6769302029843959742 51374863295393716507 51379708376648538397 38159391707496333854) (.w4 51411132748022307115 4100919763150330157 41636170894706366770 51447262766345902395))) (.seq (.w4 51451766523079444409 8183433137478307490 51482906461906032971 51127507623964596557) (.seq (.w4 959659610056055122 51518961990803544411 5181784501234958973 6138799456412129634) (.w4 51555247867387074923 51064457778986506605 51571058689977506162 51591379053506615675)))) (.seq (.seq (.w4 51595882810675300453 1058739626498196694 51627063500151609739 50659134360135686541) (.seq (.w4 41636172543986391442 51663372054162463131 4100921690186059549 51679121166662785442) (.w4 51699087215491701163 2767856472360769965 51714890822537075122 51735391921211857339))) (.seq (.w4 51739999097481091517 6138801105692148254 51771423535731464651 51776028169384778189) (.seq (.w4 8435637190531092270 51807553484890986971 51812057239530002909 51822960446047928926) (.w4 51843567235277937131 48938760954521606637 6724269881890331122 51879249617416772091)))))) (.seq (.seq (.seq (.seq (.w4 6857126308453046781 2130598536852407606 51915252504660171275 51920144457766012069) (.seq (.w4 1337965277315205714 51951563738669275675 8451401129265988197 3580395602666471818) (.w4 51987314017576311339 38184166141228505645 52003428649644481074 52023360682332412475))) (.seq (.w4 52028231673462936129 38969938897707877082 52059658309946464843 52064260745361902889) (.seq (.w4 1058743199938249942 52095786063011404379 51974189027694498417 52111515178146594982) (.w4 52131815134639315563 52136318888777636377 52147245526480193874 52167496623010241147)))) (.seq (.seq (.w4 52172347958337231485 52183270200332648802 52203873276159220363 52208377030423894669) (.seq (.w4 52219307106251965034 52239801195540142747 52244406102298745501 6769308901844062142) (.w4 52275583220920244907 52280435173743680173 8183439459718399850 52311897066311408315))) (.seq (.w4 52316464248654676541 8525713306278563250 52347887586603326155 52352493320553650873) (.seq (.w4 38411600708389177574 52384018635207367387 51956176828225051257 52399721021461912290) (.w4 52419669134507399915 52424551461362096877 1346976324890004270 52455970679131626235))))) (.seq (.seq (.seq (.w4 52460580535424277245 43113359544003986298 52492006554258791179 52496609608149501725) (.seq (.w4 42122567900862498874 52528134923252030235 52532638680048486329 8435642963011174442) (.w4 52564163994725276459 5181792470171933485 49823723813426060082 52600193069387242299))) (.seq (.w4 52604696821042010941 51904387116151210410 52636222138865048395 52640725894917544781) (.seq (.w4 49004069231004637698 52671900744066161499 52676754967644344189 52687946449828055558) (.w4 52708162431393880939 52712784036735245165 52724038537487204966 52744309356677454715)))) (.seq (.seq (.w4 52748813110540524413 38276495743248107454 52780338429055622027 52784842183341263881) (.seq (.w4 37249675303087653538 52816258649342237595 52820871254394035101 49004070605404637118) (.w4 52852389288627821483 43714593082954222537 5229017631057397482 52888425644060990395))) (.seq (.w4 7766861132785796237 38429236737491225558 52924348338083093451 2722829822273543117) (.seq (.w4 42122571199422553042 52960483786014481371 52964987542836103097 52975898718274191402) (.w4 52996172973956291563 53001016614735053437 158030421344256890 53032541929820806139))))))) (.seq (.seq (.seq (.seq (.seq (.w4 53037045686103464957 53047904360391903166 53068459403855944715 53073074758533012425) (.seq (.w4 38258483818658663986 53104488197947808795 53091089431461125149 38537707270435658786) (.w4 53140515829666962475 5181796868001913901 49823728211506125874 53176626471584816187))) (.seq (.w4 53181161974229914853 4418437043236768682 53212288718916967499 53217191046051814477) (.seq (.w4 1554103287449279406 53248716362982513755 41291659506838953053 44365366287773097058) (.w4 53284745434801790059 53289249189100543085 5895618545654318034 53320371811445267579)))) (.seq (.seq (.w4 53325278259239476349 53336151160515331946 53356803579003952267 53361307333724737405) (.seq (.w4 7048540600021159318 53392483762593488027 570112776567804605 37925215796984700066) (.w4 53428861720618753195 47677765153743192637 39105163297404378290 53464890792583257275))) (.seq (.w4 7766865530516167605 53480536897179507906 53500797683844144331 4191007698842836173) (.seq (.w4 53516295145620659410 53536607540612324571 53541452692371823837 49085140896297389446) (.w4 53572978010865949931 53577481764857470189 3499705742933233250 53609007080150293755))))) (.seq (.seq (.seq (.w4 53613510837017530181 3544742014086939986 53644920980826643723 5181800718259739917) (.seq (.w4 41636187937266621714 53680977128199445787 41345706001820290845 8435651759171329314) (.w4 53716981873403649323 53406346076125682989 38537711943395728690 53752782590481423675))) (.seq (.w4 53757627121878719805 2580972793349671806 53789034038607109451 53793656196512352509) (.seq (.w4 53804536035869083442 53825092316283690331 41345707101340307229 1247907853408034146) (.w4 53860864102461758827 53865714339443662189 1031727924470746502 53897140427038023035)))) (.seq (.seq (.w4 53901743412209258153 53912882461432234442 53933268729498066315 53937772481280236941) (.seq (.w4 3499708491733287894 53969297799139450267 53973801556007210821 3067363202385707770) (.w4 54005326870549781931 4839529893196989553 1554154002469248434 54041242558421687739))) (.seq (.w4 41291665555091899533 44365372335133187522 54077034410686963147 8352338152272453069) (.seq (.w4 54092790395134959058 54113414088867077595 54117917840699055581 527334112068764242) (.w4 54149097914604084715 1569917666324122789 37700045711264865778 54185103896758869499)))))) (.seq (.seq (.seq (.seq (.w4 45696187090180260413 6165841395296656322 54221143551457254923 858349472168828429) (.seq (.w4 54236896237370367506 54257123282771926555 54262034128277102109 8886016119988420842) (.w4 54293559448448949803 7145375104528812149 37907212393643925042 54329220940268985915))) (.seq (.w4 54334092272362872381 6625209656808442814 54365494790944087627 54370121346241027661) (.seq (.w4 54380996788206061362 54401646663788813915 54406150415701007965 7832174906703744674) (.w4 54437291182255136363 54442179490693799425 54453091215887697658 54473349047614856827)))) (.seq (.seq (.w4 54478208559832391293 54489415781536632134 54509387327923707531 54514237631713009293) (.seq (.w4 2580978565829757822 54545660010367704731 54550266705667710621 38258495088738850078) (.w4 54581704612868415147 2587734480669902621 49103163266327010994 54617463960821194427))) (.seq (.w4 8712630248031936189 54633482522389798594 54653442798782668491 54000828373801393869) (.seq (.w4 54669606908202999506 54689879236707770075 54694382993661517533 54705586433359220102) (.w4 54725865224526782187 1614958059760934637 38970050841892773618 54761528227773177595))))) (.seq (.seq (.seq (.w4 7244457869771016293 38042323955905093378 54797571868201213707 54802470209683457209) (.seq (.w4 54813315414423896134 54833995524664352539 54838499280584728349 43915018419756224094) (.w4 54869644786686648107 54874528350404370221 4553557951418075070 54905926746260004667))) (.seq (.w4 54910557424694091581 54921428743521978162 54941983099791236939 8712632721947778893) (.seq (.w4 54957741695579348818 54977701971972218715 54739421186591317853 41870385288450039650) (.w4 55014050177121148779 4100947254026440477 55029799289621471090 55049759566014340987)))) (.seq (.seq (.w4 55054673711998984061 113010093230803946 55086199027724345227 55090702784875221725) (.seq (.w4 6102797872513549078 55121873991063723931 53226212811080490909 8435662754371493794) (.w4 55158257171299983275 55162760925722468269 38537722938595869098 55194157259867447227))) (.seq (.w4 48938786515823910845 49004088747484929986 55229933099934703563 2677811417964612221) (.seq (.w4 7048554893781370706 55265930630153789403 8451426417277928393 6670252799962252690) (.w4 55302233683736551403 55306877213219229353 55218676764311945482 55338031723624685563))))))))
def a3 : List (Nat × Nat) := [(5761,74357830281905344559308966),(5766,42539859952037943207668696941655728153),(6131,74356870862035935812640807),(6132,7822104063535214690325),(6135,77380144799410672320635025),(6136,9076653871010986516630),(6138,75566091816042196142121111),(6139,7822230224806444441732),(6141,75566682111852555317665946),(6143,23386847580523345156404733552019227575362502598685)]
def s4 := carry4 8 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 8 (evenMask 3565) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

def p4 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48164168481195165061 39177179247550529898 55374037362182086667 38184191982766412353) (.seq (.w4 5346195334155362322 55410336432905150491 55414964430983946269 37312620625944003174) (.w4 55446353272737259563 1569927562004268217 55461884681935282226 55482410931938549819))) (.seq (.w4 55487022574894604349 38060343852014633374 55518426122503217227 55523051647662819145) (.seq (.w4 158049662944563130 55554445161358581851 48380342912592142429 3328179111616987806) (.w4 55590214473635487851 55595109791443978033 45284064396728746054 55626635106302713979)))) (.seq (.seq (.w4 44480226184980095101 1635231165362079190 55662270761397805195 43858729712293249741) (.seq (.w4 1824382624591667346 55698561586393407643 45894357017664703573 55570340852511167054) (.w4 55734594506583072939 47263451579338219693 1346938048334397974 55770340385518411963))) (.seq (.w4 44471220086255652337 37916230862978834626 55806369938453717195 55811284222854579905) (.seq (.w4 55822467527420567730 55842677599111373019 40877348132351664349 4553176146061951730) (.w4 55878838611706798315 55883342365614956781 55894178431702532138 55914867683457392891))))) (.seq (.seq (.seq (.w4 55919371437876732157 38258505534179001538 55950500104185209099 44029868696540040301) (.seq (.w4 55948245129296240914 55986552475185471771 55991429579209466141 56002267915142188350) (.w4 56022954896908771627 56027458651217482189 56038297674235905874 56058983971898941755))) (.seq (.w4 56063487723003207997 1175867301930339382 56095013043792666955 6334740912345997645) (.seq (.w4 39168234033307869522 56130912648204280155 6019489215578661213 56146801879717667170) (.w4 56167068851135209835 2587746575390084593 7354806815322694002 56203100256507421051)))) (.seq (.seq (.w4 56207604010825572733 56218799206778687182 56238709524111974795 56243633085610746253) (.seq (.w4 4994921160340539082 56275021170499281307 56279662156492595613 3076387993960712126) (.w4 56311187472083739051 56315691228551471533 56326551827343362762 56347216546219844027))) (.seq (.w4 56351720300855189949 644444744940654558 56383242320456344011 2875978597719105997) (.seq (.w4 4463497503830860242 56419274687908569563 56423778441909002717 38276523781008525226) (.w4 56455295310293524971 56459807516211306989 43725762232140562482 56490922441973064187)))))) (.seq (.seq (.seq (.seq (.w4 9099954110018642429 2707094473796379138 56527274083095831051 56531865660833924209) (.seq (.w4 56543027593642640662 56562994260946870811 56567894732732894565 56578734096317811562) (.w4 56599033297169965611 38184201327619629613 56614819037151388210 56635316081377043003))) (.seq (.w4 47695804013721969213 7796163152245056066 56671339105962058315 47416581113525854797) (.seq (.w4 55651413067563950674 56707108761836347995 56712011019271299677 55336161368528011878) (.w4 56743536337965703787 4100960447352824429 42122600336702988914 56779565407082799739)))) (.seq (.seq (.w4 56784069164126717881 959700017416634418 56815175498633732747 56820098235241882249) (.seq (.w4 42284730473048331090 56851533253506654875 56856127307402446029 7534586655950127774) (.w4 56887503569784300203 40129758565612413613 3697889415497910098 56923304977304281787))) (.seq (.w4 45507056793457287869 38970081971943640170 56959339546761388747 45173790699165585121) (.seq (.w4 2004536505366635218 56995739838117995227 57000243594439975645 5949690053823170494) (.w4 57031768910339924715 2587753172504437485 57047107426799477490 57067409579453342459))))) (.seq (.seq (.seq (.w4 57072301739318460989 39132212658048992966 57103725352145019659 57108330811217431553) (.seq (.w4 7156653517014172822 57139717590404457243 57144359879948133149 57155202407797244582) (.w4 57175885199991530283 49127952818214036269 6075792217789588274 57211822532166050619))) (.seq (.w4 41084524158719386429 1698293654865470274 57247805630735082315 57252447098813304105) (.seq (.w4 4463504100950958218 57283829479953818459 57288476170685014877 57299329346912012082) (.w4 57320001487435359083 56468821312870310765 42284734321368392562 57355885081131115387)))) (.seq (.seq (.w4 57360534311178363773 57371789293490405802 57392059628989866891 2551727124171744141) (.seq (.w4 57407391961036229686 57428088701179290523 57432592457297846401 57443481368635786194) (.w4 57463723532322235307 2767900452937032621 4553577742778393522 57500005217017684923))) (.seq (.w4 57423585807703499709 51940448555206861762 57536175918976492491 57540679670886065101) (.seq (.w4 57551938432556467750 57571777350353445851 57576708742745711581 40258116413211675742) (.w4 57608234062607180779 57612737817032287213 6598213073124591474 57643853155056903163))))))) (.seq (.seq (.seq (.seq (.seq (.w4 8037113391325930493 39573569819611390978 57680292204398142475 858375860369253389) (.seq (.w4 57695625773178577938 57715931571100476443 2875988768416621597 5868630758130607138) (.w4 57751937553255261227 57756854102243697709 230124299542725766 57788257927016113211))) (.seq (.w4 8712654437274117181 47283733481189696578 57824268513375839307 41345737613020759837) (.seq (.w4 48031331294213203026 57860437563610391643 57864941319910351965 1347017831770636542) (.w4 57896466638138664043 57900970389667603565 41636213844756808294 57932495707782669435)))) (.seq (.seq (.w4 57936999464893695929 4463503001479172946 57968110747698488459 57973028536792671365) (.seq (.w4 57983897724630467266 58004121677655598235 4100970067987817629 58020189442369545378) (.w4 58040506647724582059 57117345154029872301 58056338086158009958 58076203048636671163))) (.seq (.w4 58045086952309679293 41636221747507127490 58112641067267024075 58117144824388536249) (.seq (.w4 959710187976807250 58148670138824156379 2209459325091210357 58164350947381109986) (.w4 58184260989836485867 58189202966982190317 58200455885582385406 58220285045213652219))))) (.seq (.seq (.seq (.w4 58225232039157982461 4418475526437339562 58256606999522469131 58261261110821545229) (.seq (.w4 42284307848350294014 58292406136052278555 55964425576905467157 58308165693913059858) (.w4 58328669403927962923 7721866642276508973 58335487595792698858 58364422842005742907))) (.seq (.w4 58369348326511109437 58380587295023434378 58400437345375642955 55234843258865870157) (.seq (.w4 6732885792826199714 58436902714200450395 47227443399326696701 58452259097923160634) (.w4 58472931785887081835 58477435540074685805 158072203104904530 58508806517085595003)))) (.seq (.seq (.w4 8928832717928005885 58524325488058328450 58544989929689736587 58549493687176135293) (.seq (.w4 39465490300554594578 58580885276726551963 58585522758101525917 58596401224042302154) (.w4 58617048073554781611 58621551830974089145 43815965891331253590 58653077147724965307))) (.seq (.w4 58657580901736408509 6309990668493013974 58689106219332429259 58693609974772025157) (.seq (.w4 38970095441063855098 58724980536162543067 2587766088712087005 41825377879696738594) (.w4 58760745038076077547 9099971424990553581 58776790606399038962 58796755555716326907)))))) (.seq (.seq (.seq (.seq (.w4 58801697190468914813 58812514082784957050 58832789300539713035 58837726259319694861) (.seq (.w4 43788948141870288306 58869251579142366747 43156192633878242845 43960085202590393890) (.w4 58904879330174854699 7721871040201909805 58920608857624307250 58941194412535998011))) (.seq (.w4 58945813476911375933 37916255052419187670 58977338794507396683 58981842549963777505) (.seq (.w4 58992691053239092218 59013363332130432603 59017871620851394141 39465493873994646622) (.w4 59049259638000346731 59053900692760847981 59064775585316096714 59085426008415430267)))) (.seq (.seq (.w4 41345747233820903197 8435692991171946114 59121455079905453707 2875999491702131453) (.seq (.w4 59136777654021023378 59157066959268505243 59161987906306074269 38970099014503892682) (.w4 59193354897436337835 59198016980093527725 959718434376912278 59229542298975626939))) (.seq (.w4 59234046049864935101 3914080064811960490 59265416614647064267 59270075123942844109) (.seq (.w4 58335486565055073686 59301199464660887259 47398586779188881117 1202913638894954210) (.w4 59337468779850524395 6334765654802694397 59352979023449712370 59373658583317767931))))) (.seq (.seq (.seq (.w4 59378162339693750013 41852404425301051186 59409563413690607371 41345749707740940061) (.seq (.w4 8435695465091983122 59445716727027623707 59450220481285482269 959720358536938070) (.w4 59481330186907182891 59486249556308158253 3914081988972012834 59517380630563415867))) (.seq (.w4 59522278628448298709 38537756199076366250 59553641699415844683 59558307700282779469) (.seq (.w4 55336183084048344354 59589432176365168475 858390432080201981 43815975512114620258) (.w4 59625461867665844075 59630365840688572269 59641230496497536866 59661891158720800635)))) (.seq (.seq (.w4 59666394914839881597 6436099154699502250 59697920230708373387 59702423986854193037) (.seq (.w4 59713249401474254782 59733548255744780187 858391528222255005 47544957103097407394) (.w4 59769823140196280235 7559748048732317613 59785633687908804530 59806007448319453115))) (.seq (.w4 59810511200168208317 59821381972025803682 59841629151532574667 59846540275539011529) (.seq (.w4 59857346997372456530 59878065590075287515 8352382411064739069 40987717145165981666) (.w4 59914094665071224811 59918598415905482733 58299554387658162906 59950088621336455163))))))))
def a4 : List (Nat × Nat) := [(6144,9224371956933029699738),(6145,77380661420849020523733151),(6153,2854839792544455160452336269562833193359425600),(6168,312045581043632262895232555553116404949028993325121540),(6171,68010010309046486986596494),(6173,64079710042153387656708245),(6178,9335119980317432610880),(6184,963886329338462359),(6189,6003873047657216160753327263784998),(6201,75566534537902714285973658),(6307,77380587606841782475268283),(6313,2854842514969604911804100045880955581680894016),(6314,75565944255605353687105695),(6472,191585055379625465449784637196479856322498386437939229),(6484,151404298298509491373709321945203787395745703238773777977210904612),(6488,9372026976513209409600),(6630,186345845862943855314568346648092853571035784049696809),(6655,7068244341510888029059340252049212326809224642583145075576923586738552861)]
def s5 := carry4 8 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 8 (evenMask 3565) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

def p5 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45408000693608146941 38258536320739444054 59986152805400995851 47263484016185837821) (.seq (.w4 2644070742373591058 60021758774968739867 43777698179481078477 43671863622598813730) (.w4 60057786884795033643 3884812951971194925 158084297825078914 60093797608593713211))) (.seq (.w4 47542708016452495421 2004560419926992962 60130269093504378955 6226685311105892733) (.seq (.w4 41248927847713499218 60165855477513742427 60062715530273122397 2707122511556798562) (.w4 60202228284235343979 60206830994528669129 6436103277899563690 60238257974580242555)))) (.seq (.seq (.w4 41246676834937759869 60253727536278562946 60273941593699018891 60278889138326620089) (.seq (.w4 39384438701502122286 60310414452963567771 47542709667002844861 60325723557669529762) (.w4 60346037808087066795 60350947282124564601 60361809529295211146 60382472596295936187))) (.seq (.w4 60386976354023507197 38429676405139587994 60418089904571050187 60423005424791611597) (.seq (.w4 60433851730174567778 60454076920150255835 60459034496530671837 55336189956048446754) (.w4 60490519751249520875 60495063569720429569 38429677229779584998 60526145712136284411))))) (.seq (.seq (.seq (.w4 41588952605379029245 121639885438085378 60562201450523027723 60567121713517315437) (.seq (.w4 8156481084355143950 60598200285852231963 60603150782033586461 8093013081313905290) (.w4 60634512344427424043 60639179857316303417 38258541543459521046 60670310311906666811))) (.seq (.w4 40327945812755353073 60686306471874292034 60706300695688669515 2560759608975845709) (.seq (.w4 2707126634756860242 60742763315761146203 60747267069595904349 5913689844324631622) (.w4 60778382685145033067 60783296141689383277 8291590722456256866 60814821459466283387)))) (.seq (.seq (.w4 1083579759368866085 60830185608555948418 60850848881960970635 60855354288710094505) (.seq (.w4 3499761268694060226 60886445299269265819 60891383360609059965 60902233032115486786) (.w4 60922908677375682987 60927412432508028197 60938236815247034510 60958935207539534267))) (.seq (.w4 60963441503609556937 8291592096856277730 60994966822057568715 60999470573056977357) (.seq (.w4 38970113033384102394 61030599588735773147 61035499645046647261 6075821629950004094) (.w4 61066582549865851371 61071528718985619949 61082353034123429682 61102905603686296059)))))) (.seq (.seq (.seq (.seq (.w4 61107557790883539453 61118417015516579778 61139083108503677451 61143586860834253325) (.seq (.w4 61154843492149496938 61174700139571472923 61179615935800803709 7363852222898000506) (.w4 61211141250376952363 61215645004432960045 9075220356178789274 61246754778676095547))) (.seq (.w4 61251674076419484221 3067418728146537098 61283199393717709387 61287703150319659597) (.seq (.w4 61298525816249795702 61319061412101909083 61323732223396678941 41366030509065259066) (.w4 61355257537985407595 61359761295295662009 61370563069326790306 61391104642992204411)))) (.seq (.seq (.w4 45200846103757220477 61406594752565897858 61427315681578871435 8928854979642157709) (.seq (.w4 55651342355499215506 61463298783415790235 61467848510190414493 38970116606824170086) (.w4 61499197906784250539 61440827184788564653 50008901968358066 61535402897111673531))) (.seq (.w4 9099992590264330941 5913695891684747970 61571016219608378059 1083585528747813581) (.seq (.w4 61586790345998232274 61607006396283513563 61611964797270911709 6769380370645140138) (.w4 61643070446396140267 61647993867077970669 61658803615977832550 61679059317401217787))))) (.seq (.seq (.seq (.w4 61684022941024283389 6075826577790091946 61715548256614378251 570176273477561101) (.seq (.w4 58299568131658378002 61751419414579931931 61756081086184294173 42122638545023551546) (.w4 61787450685502155563 41345767849821212445 8435713607172254514 61823171206950579003))) (.seq (.w4 5181863116840135485 60659455161040530242 61859203302506523467 61864168301881223801) (.seq (.w4 41041775459094643830 61895540787417082715 4100999755014105949 61911299520644148066) (.w4 61931296630676548459 6334785443049270125 61947034816780069746 61967751759808588667)))) (.seq (.seq (.w4 61972255514231073661 59956894718690748650 62003315192055884683 62008284586158877581) (.seq (.w4 58443685518774256346 62039781457265847195 62044313660985994141 38970121004904220362) (.w4 62075658659121228715 62080342732240080045 4076231366917621618 62111460544430107579))) (.seq (.w4 62116371801785527229 38060394429935404186 62147713229506374603 6884226249982217713) (.seq (.w4 47571997117821905874 62183802499666963419 62188429948971930597 62199529896812627942) (.w4 62219802434507795435 5614211703494700013 62235272889529953266 62255984337667386363))))))) (.seq (.seq (.seq (.seq (.seq (.w4 62260488089574861821 38258553913059707018 62291561717301406731 6226701802703964101) (.seq (.w4 62307367317211606034 62327574021648051227 43777715771801356217 3067426974546684962) (.w4 62363660199432186923 62368575305134926893 62379369385916501602 62400100625704709179))) (.seq (.w4 62404604379301964861 1392088462924861654 62436129694870563915 5181867789867838541) (.seq (.w4 44590616363542670418 62472158766331227227 6334789569363050749 62487466772095986786) (.w4 62507745082227190891 62512691592809966701 9075230251858922430 62543747147371801723)))) (.seq (.seq (.w4 62548720666549185661 58299574453898469374 62580065940584688779 62584749738454969485) (.seq (.w4 42437896841179562794 62616275057481772187 44435243514955319621 38546787038011474658) (.w4 62652304128390884523 2146443288892959917 38348473623269753818 62688147657874631867))) (.seq (.w4 62692836954131950781 38483737192988282390 62723925078740462795 5470100363650821325) (.seq (.w4 2788067183353025362 62759920685412412635 62764895096046619249 5589018972886271510) (.w4 62796306820574637291 6956288788719225945 62811721890836409586 62832016002917756155))))) (.seq (.seq (.seq (.w4 41949258169978736325 6003620412310556458 62868005217615113483 9063973966120747877) (.seq (.w4 39123249714474926174 62904507631605017883 62909011383656148253 7516841500702818458) (.w4 62940345527019138347 62945040457598258329 39087078668143299834 62976147683624512827))) (.seq (.w4 2984115294919462141 37997190515891519990 63012594847182384459 63017098599483075917) (.seq (.w4 38006198127465218626 63048623919428955483 63053127673201847645 38222531163400848578) (.w4 63084478032408898923 426071529865637229 63100266040135675250 63120245764140461435)))) (.seq (.seq (.w4 63125185814811919905 63118016899453946946 63156709899046645131 7487716293271645581) (.seq (.w4 7688126514468908434 63192318270309035419 1723109048535745149 62991868762172321186) (.w4 63228290236322835883 63233273032813604269 63244116039759185090 63264798004582444475))) (.seq (.w4 48155221755422854229 7885851278181286794 63300349340809850315 43966874374363704781) (.seq (.w4 37114647579227734398 63336663255424855515 2722909263858789853 40546390770164067810) (.w4 63372885564218568171 7974106705726015781 63388199204567269634 63408714320516902395)))))) (.seq (.seq (.seq (.seq (.w4 453095599682897849 63253540641126105594 63444943709987302923 63449447463969385997) (.seq (.w4 8183524672519670614 63480537648102796827 7487718767061650557 63496586655658017578) (.w4 63517001851820207659 63521505609233755389 63532591125984329834 63552835419974561339))) (.seq (.w4 44435250659726224957 36970534315311918658 63588872257174400587 63593563749679918669) (.seq (.w4 43968954344691090102 63624893014016683611 63629592824930651105 63640435761928356274) (.w4 63660968265404018283 63665621896829620125 40150076476875490202 63696726307686739579)))) (.seq (.seq (.w4 3848811917595143805 38564809682921090690 63732735931973791371 40787336338076364429) (.seq (.w4 37916291611459734598 63769205357114715803 40111796668814618269 63478723371294682786) (.w4 63805234430175506091 63485479011243290285 63820517830785126074 63841127368794205883))) (.seq (.w4 63845767253127884477 63856585041993664250 63876805833922866891 63251292376937557709) (.seq (.w4 63892883356802510546 63913180564789817051 63917825396747038429 1202948823535454770) (.w4 63948868788084174571 8928874223882759917 63964665042145537778 63984956065379938043))))) (.seq (.seq (.seq (.w4 63989883542425071357 64000696038189843050 64021408857930231563 7487722890469338893) (.seq (.w4 959755268297486098 64056961570058694427 38184258225187876637 37141674949472055074) (.w4 64093467004201758507 858424792045088557 95064689602359090 64129496074067013435))) (.seq (.w4 64133999831516188105 37871258638866071974 64165074830437281611 64170028903415172065) (.seq (.w4 37474942146537459290 64201361806532439899 64206057973822025565 38456727140184230506) (.w4 64237162935927074667 63809741479337553773 4427528630652792690 64273419400574562171)))) (.seq (.seq (.w4 64278116119112077213 3544823378568151734 64309457199847075723 64314145187763613581) (.seq (.w4 64324942841873566150 64345473902240231323 64350174259514208157 43968954344735130294) (.w4 64381497751458967467 45894423263346716325 40150081974475583410 64417302248107962299))) (.seq (.w4 64422232406707930797 6003789874632475366 64453559468669693899 41345788189497642701) (.seq (.w4 3076450391721668562 64489310845163171803 5181883454289375197 64505125584763776994) (.w4 64525330983530164203 2587810346025381869 42897278846691602418 64561844939059785723))))))))
def a5 : List (Nat × Nat) := [(6657,69288362319608648145198593040860946468),(6916,129665300292816141929332756),(6951,12857061558881264801071415011154468622574951595919869745594397),(6952,9224480056518695411859),(6956,347127231130464300267709311706928767983680),(6957,9003002020299303198916),(6958,7859141737249454194841),(6962,2596462903820788784844207510978601),(6964,20106926453279003920815566687612117012),(6965,7084360455804573655081),(6967,76473450488741794644385856),(6969,732891031327367254858700980249),(6970,74357461130824696754151574),(6971,4949492320208892379603797974220932),(6974,4564077011371677268906331916632196),(6975,77078097640791172657332374),(6976,1032474637598514408136645189668),(6977,77380440041904638390608025),(6978,9408960976715706179734),(6979,77380661420849020725059743),(6980,41377170861125715436479062354275909696),(6985,604183958144391328745703800983),(6987,72544367774492861045989440),(6989,62480612138105511937636819599675269140),(6990,124826092304153396034314266),(7002,8539211392360552565913997650665497),(7007,2596457950851226082235384177336345),(7009,6003892858324622163161965501030405),(7023,41875712499081854620391475250209300509),(7024,619043772456416678751228846226),(7025,1148518522441556137),(7026,9371810751499528446016),(7028,118479194907224741941420038),(7030,995382389537726613),(7036,174245675710953281637096638110207630901268),(7038,1135039063399366828),(7039,981902380739747991),(7040,93091014622876103306747924),(7046,2535551292152935310741337165635604),(7047,7084382990851113943104),(7061,347127729367801738261776936429156018618432),(7145,1569466268054948017433373064697339972597656926382648008733),(7147,5172606255302389894927298474508434),(7155,2854842513307583010483101550837253616377675840),(7167,862822383364587873845820660788093403144309124649649145476915776528413)]
def s6 := carry4 8 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 8 (evenMask 3565) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

def p6 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64566348690943668221 37574024362019668262 64597874008285409291 44480294630127857677) (.seq (.w4 64613157000245571602 64633903080411918363 64638406834647232541 5697546749251292130) (.w4 64669499910245216299 9100016508248804437 37871262762066145330 64705961226433359931))) (.seq (.w4 45894425737247879229 40150084448395620418 64741561421297512523 3848819889054445645) (.seq (.w4 38564817654441209938 64777571045584564315 64782523124165668957 64793779547786838058) (.w4 64813565963903594603 45894426563360616557 40150085273035632754 64849647812360695931)))) (.seq (.seq (.w4 64854581269495547565 6003793173192524518 64885905032922427531 1723121967865557133) (.seq (.w4 64901709808198879146 64922135657642619035 9100018430791413917 37871264686226174114) (.w4 64958164729711456427 64962668483644770357 1311043186112464774 64994176622975414459))) (.seq (.w4 45696269554181492621 8633896455096922306 65029779977716003019 65034726625384362189) (.seq (.w4 65045557540079668786 65066251943157592283 65070755697593184477 38321625748483213906) (.w4 65102076715537166571 1723123617175964029 65117610736075305202 65137882449136742651))))) (.seq (.seq (.seq (.w4 65142813841281544445 65153586756538207166 65173849329909264651 63602583043282071821) (.seq (.w4 7589062715946987794 65210368233003184411 65214871984783257885 65225702830855028778) (.w4 65246397305997390123 62620798876363551021 3499794804054585650 65281950839257329979))) (.seq (.w4 43777738311961691841 37916303431299920194 65318246405287080267 65322959200488026445) (.seq (.w4 37474950942697590166 65354484520702341467 65358988275077116253 40150089396235682714) (.w4 65390079767676612971 3848824836856770925 38564822602281283954 65426089391963664763)))) (.seq (.seq (.w4 65431046418309345661 36970548609072132006 65462571737498677643 65467075491778031789) (.seq (.w4 65478330058441375778 65498592219495559579 65503104562132971933 38456737035864377962) (.w4 65534629880186696107 570205407405699501 65549905722793132142 65570195852553253307))) (.seq (.w4 44002920492370231549 65585990801065669058 65606688021771612619 65611191777759621581) (.seq (.w4 65622283893194244262 65642551825238487515 65647220849659113949 65658329114170245386) (.w4 65678746168922894827 43984906914935108025 65694318947248009714 65714287469978087931)))))) (.seq (.seq (.seq (.seq (.w4 65719278995070798841 65730370284257427622 65750804311567921675 65755308066969749165) (.seq (.w4 6003800045192626918 65786624958448955931 65791337135130571293 36970551357872173490) (.w4 65822397428024373803 45894434260025896533 65541387668790604338 65858675199507067451))) (.seq (.w4 65809352085486203453 65874652804267536962 65894715266522313291 65899424351079658061) (.seq (.w4 65910530693317673654 65930458671556489819 45696276701039063645 37916285426834738850) (.w4 65966978743495979627 62827969958458967445 38970150966824694386 66002798565209043579)))) (.seq (.seq (.w4 66007511566770270845 3067454462551278262 66039008434715259531 41345800285661693133) (.seq (.w4 37817230011977855634 66074562795804979867 66079569710705570461 66090658254468023634) (.w4 66110598052456854187 55288945280119763629 8291631404696892082 66147124100291785403))) (.seq (.w4 66151627854484632201 959771486217702790 66182675025391416011 47416653682877139197) (.seq (.w4 66198722105542865618 66218971897091224283 66223686000007475933 37213749036310216842) (.w4 66254989561557054187 43777745733721803745 66270804026279752434 66291023649977823995))))) (.seq (.seq (.seq (.w4 66295744145454288797 6003804168392692594 66327060830775046923 66142622031371072269) (.seq (.w4 38276599373009679122 66363298531243619099 5470128127948358269 1824464263952888610) (.w4 66398843821788132139 66403831361151175933 248204669253191790 66435356674970252091))) (.seq (.w4 66439860433000362813 66451116167944601642 66470948076354958155 66475889504949138017) (.seq (.w4 38970154815144751538 66507414821402211163 66511918576848078509 6003805817672712934) (.w4 66543229695891239787 5181899122414482285 55750567576487223434 66579472965284557691)))) (.seq (.seq (.w4 66583976719159686013 66594758978345766278 66615502037081289611 66620005792544999353) (.seq (.w4 113098329712102026 66651314712564888475 66656034864443949821 3067459960147152546) (.w4 66687053375955170219 5470130601868395133 66702818431374095282 66723087601814893499))) (.seq (.w4 66728093004515799997 66738912305739597330 66759618324872721355 66764122076326659197) (.seq (.w4 7354887630043873346 66795456976122967003 3425497195682203361 41636288268468122594) (.w4 66831467768641123307 4101037414667783965 66847244712529523698 66867259827064828923))))))) (.seq (.seq (.seq (.seq (.seq (.w4 66872209292124255229 6075866160510664754 66903734609679905803 570215856569321853) (.seq (.w4 48382681334909137938 66939253786871493659 66944267438125249565 66955519326239458602) (.w4 66975293785167262763 66980296508118955053 2058656117536197010 67011732700025484347))) (.seq (.w4 67016325583433650077 67027495075384787826 67047850901057467467 67052354651485926477) (.seq (.w4 67063131415474210194 67083414054932477019 67088383725565408349 38970159488104809190) (.w4 67119909044863267947 67124412795397108845 38970159762984814362 67155938116748080251)))) (.seq (.seq (.w4 67160441870342714493 95088054402700270 67191967188614018187 3848838580515140749) (.seq (.w4 38564836346281489554 67227529243016721563 45894444978671482013 4859441124912034978) (.w4 67264025328598283435 67268529085627528365 38564836896041484982 67300054060781171899))) (.seq (.w4 67304558155173986981 38312555464878871254 67335582714031142091 9100036845506658473) (.seq (.w4 8002965965609268434 67372112479193298139 67376616301164000461 3076472657001975546) (.w4 67407689858235397355 67412645374322282365 8435756488452883066 67443701612826227963))))) (.seq (.seq (.seq (.w4 67448674446221265657 36970564002352349294 67480199762507625739 67484703514675148045) (.seq (.w4 38564838545321509786 67516007215459890459 67520732590019186301 6967583834570113614) (.w4 67552257904041686315 1434911929139492141 67568019183519036722 67588068726512186683))) (.seq (.w4 67592790730232591677 67603575740295955126 67624314125764687179 2560812389021515805) (.seq (.w4 959782756297897298 67659892949211313499 67664848874018993501 2707179686597626410) (.w4 67696149413858801003 67619813152686634349 67711640141126595954 67731953979227272571)))) (.seq (.seq (.w4 67736907021412991653 67748165024050205398 67768432335422911883 67772936093311961469) (.seq (.w4 3373713256088499402 67803995492911838619 44480319095431777265 47698141063548925346) (.w4 67840015974876214699 570222999996495277 67855748732141073842 67876035563487393211))) (.seq (.w4 7487752302302623165 67891793746958644674 67912324807325283787 67917052379754952141) (.seq (.w4 41095864834463777690 67948105183437944283 67953081451090310621 67964329697278299958) (.w4 67984606769173919211 1687116810517509613 158144771425980034 68020408930645734907)))))) (.seq (.seq (.seq (.seq (.w4 68025139596604739297 5949774167104425634 68056146631963342347 570224652729454461) (.seq (.w4 68071950101569762834 68092693982276646427 68097197740402675325 2004621443287879174) (.w4 68128637227428378155 68133226812301661497 68144295698938874882 68164515528795387451))) (.seq (.w4 44002940281914947133 8291647072857126466 68200283672841188939 43777760573277894221) (.seq (.w4 68216092983603131986 68236810272156841563 68241314026845664861 38456757926744703718) (.w4 68272385453506852459 66547960842930648685 48328648584820848242 68308639375533700731)))) (.seq (.seq (.w4 45894453226746181105 48103468878332327554 68344421950669616779 65944479040969930381) (.seq (.w4 113111523952298578 68380926557686494875 8352447282745705085 95097400322848418) (.w4 68416493219887609515 47416670725437418749 37132701010697811634 68452488206926116539))) (.seq (.w4 47443692598081637445 959789078537991874 68489013775644653259 68493517529503528653) (.seq (.w4 6724396876452202002 68525042847329711835 68349402614544496349 48328650508980877026) (.w4 68560840954681128683 3848849029775249309 38564846791721645810 68596944724651308795))))) (.seq (.seq (.seq (.w4 68601604745263871741 6003821760712951626 68632899923112785675 67989115472468277005) (.seq (.w4 68648876840678487826 68668680160450082587 68673662889348581057 1950582645839498506) (.w4 68705188206774744875 68709691962685156605 8516831177425685290 68741217276560832315))) (.seq (.w4 68745721032827762493 68756805657981502134 68776767514922350411 68664656514436593485) (.seq (.w4 68792523842967702086 68813275420650272603 68817779176605251421 68828887922315774570) (.w4 68849064527621420907 3533599253071165293 8507825077690988402 68885333563951708027)))) (.seq (.seq (.w4 68889837322179969701 62740172065366476250 68920882290689734539 68925866394078940797) (.seq (.w4 68936641230075203234 68957391707801548699 68961895464381468485 37610086694399131970) (.w4 68992953972224587691 68997924537876903837 5949781588864536226 69029206451142424507))) (.seq (.w4 9027992174691372101 959793476618057666 69065009435962931147 69069982677958162381) (.seq (.w4 3499823941334991626 69101507995835201499 1723154128856438105 69116807205413091298) (.w4 69137354346137286635 69142040825472765225 41095874180383903430 69173566141647452155))))))))
def a6 : List (Nat × Nat) := [(7278,9298167925027919241280),(7322,8855513621256119574592),(7329,42374010735751813326957882967153958976),(7388,191585237431709892162800813966780651950720824136507421),(7471,191585237431709892162800776828579473389312577162780701),(7473,348487363596006720227979998107276252594240),(7474,9445872502354197717179),(7477,337600985641134458954380044795129833390230),(7548,191585238056134841442449464058906606124656629781962781),(7622,191585238111886704438776021912745901806277533546913821),(7623,16783369577037830480349342071565533204),(7636,42540468496128387650259170785943060633),(7679,78813595602589979191107519610676158861359671901646235213438163388892821601609246944681593318936095046084070952116249)]
def s7 := carry4 8 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 8 (evenMask 3565) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

def p7 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3848853699037001725 38564851464681715714 69209360675449763851 45894460095228311565) (.seq (.w4 48103475750332430354 69245141876196145179 5470150116586584093 69260869616939202594) (.w4 69281603537201166379 40787378667335716777 37132707607817910322 69317682429248043067))) (.seq (.w4 69322186184967616557 69332945627801061830 69353476688167729227 69358215255068276813) (.seq (.w4 2976891675696040554 69389503492323965019 69394244328765552725 45176137366941628242) (.w4 69425769642410539115 1723156598749952109 48103477399612455026 69461566171607365755)))) (.seq (.seq (.w4 69466302468869879933 8769038529038533302 69497827790044690571 69502331544462446493) (.seq (.w4 69513578964300231870 69533850265044809883 2560826956433344441 1824323595368560802) (.w4 69569885930494523563 69574389688260390141 36970580220272590954 69605681359691610299))) (.seq (.w4 69610418756457363645 37204572031425594038 69641701772936509643 9100054437742016717) (.seq (.w4 69657654776124307666 69677738953733732571 69682476900251105501 43914941248647873206) (.w4 69713757855150143723 49128048477626726637 69729568540301621490 69750030400155187451))))) (.seq (.seq (.seq (.w4 69754535046518438141 37772222328344546614 69786060361570089227 69790564117837019405) (.seq (.w4 1824490377553269618 69822089436899997979 9100055814229752093 38456770021464897826) (.w4 69857882938839038251 45894465042869680429 69621482080533641522 69893672523361581371))) (.seq (.w4 45894465321466332413 37772223427864590658 69930176649157572939 69934680405424503117) (.seq (.w4 38456770846104881770 69965725994160126299 1723160725976516861 959800623498164578) (.w4 70001992904243050859 70006738549201467757 3067485523987533474 70038263868691216763)))) (.seq (.seq (.w4 570239771129676413 70053514146518825346 70074292936839428491 70078796690772752781) (.seq (.w4 70090000340377038090 70109811701663824283 70114825765049891229 70126083494504190958) (.w4 70145842697708140971 3848861122680879533 38564858886441826738 70181890598743734715))) (.seq (.w4 70186883908696308157 2328415798039574686 70218409226668767691 40787385814127759193) (.seq (.w4 70234171878432209362 70254186237053270491 70258942054340773269 38970183677545155178) (.w4 70290220462912993771 70294971126239741633 70306043929887116598 70326245274204404219)))))) (.seq (.seq (.seq (.seq (.w4 70331000198138709421 70342056577831162590 70362276545126627851 70367029270037690597) (.seq (.w4 70378062559985929526 70398554583816895003 70403058340083825181 5310281162098098870) (.w4 70434583658161142315 70439087412535917101 38970185051945175658 70470434606507260475))) (.seq (.w4 70475116485734582413 1302078043498350018 70506123933410032203 70511145557633533053) (.seq (.w4 3950194899272205370 70542670871598365275 70547174625772862045 4580699121984081570) (.w4 70578179328428898923 70583203701431487565 70593965893044027426 70614729015057611387)))) (.seq (.seq (.w4 70619232773330455637 63478775598495434026 70650219880040790667 858474820241488441) (.seq (.w4 70666045477318720146 70686787161316031131 70691290915794614941 8291666314457399662) (.w4 70722816234721278635 70727319985219992237 70738061289918958902 70758312179450673851))) (.seq (.w4 70763349056887749309 2851318514353831946 70794404474796538571 70799378132825297973) (.seq (.w4 37429956728184520914 70830698185400416987 63467518214346134841 1716411958016479110) (.w4 70866434306170059499 5181932111797161853 38294648406399679218 70902712829769579259))))) (.seq (.seq (.seq (.w4 70835407750413187837 70918225066233592578 70938472246441835275 70943494419072711437) (.seq (.w4 70954743833123750114 70974536433993415451 70979523492320136177 9093309247169366326) (.w4 71011048806063700779 71015552562885851949 38970189450025241194 71047077880325110587))) (.seq (.w4 71051581635204774717 71062648667329413574 71083106949666601803 71087610706695846733) (.seq (.w4 38564866033321919158 71119136021613804379 1723169520382933853 55336271320529664866) (.w4 71155165097519905643 43777783113725541229 47770224221427235698 71190691623933737851)))) (.seq (.seq (.w4 71195697922370206589 9093310896449405850 71227223237444926347 44471338005981068173) (.seq (.w4 55354286543679159186 71263002105650248603 71267756065608727453 71278782485512470982) (.w4 71299281383686044587 70745338785616889085 71314529463959452594 71335059699692370875))) (.seq (.w4 71339814209957690301 6003842651593246286 71371089321347152843 71375843281322933197) (.seq (.w4 71386868876575654342 71407368599376657371 71411872355037510621 37132514368773060766) (.w4 71443140868075322347 71447901427006719681 66018812110572515946 71479426742833806331))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71483930498905697533 71494994231582147482 71515455812619893771 71519959568886823949) (.seq (.w4 38456782940825061994 71550953477104630811 71555988642703635653 69531096589831899434) (.w4 71587253303632362539 71592017714602577265 71602733383129386022 71623031621908855867))) (.seq (.w4 71628046782468226109 9192393386811589546 71659572102543604811 71664075854343076941) (.seq (.w4 5643557155323658274 71695060901876104283 71700104926127750237 9192393936571598066) (.w4 71731095196759915627 71736133998503820397 158173358946386850 71767168937664609403)))) (.seq (.seq (.w4 570252965369873533 71782938184971615362 71803688388090559627 7487782267890960765) (.seq (.w4 1184994623746899090 71839717461690317979 43984953920966655133 71720372262503611554) (.w4 71875205575826635947 71880250288107715757 37736209749245837698 71911775605810691259))) (.seq (.w4 71916279357649484989 37357907655426707418 71947804675382344907 71952308431649275085) (.seq (.w4 71963352443778895158 71983325158397082843 44471343778593767677 653569867727654190) (.w4 72019364950534421739 7839064686410890477 72035410037821046002 72055382752439205115))))) (.seq (.seq (.seq (.w4 72060395647686966525 959816566538374454 72091380075939921163 72096424719222588349) (.seq (.w4 72107202512121908562 72127950038838705435 72132453793087111741 37736211673405866370) (.w4 72163714472034336043 3848876517775657977 38564874279722057010 72199750828197838139))) (.seq (.w4 72204511935482592573 38970198521065376362 72236031138503753035 45894483188666629161) (.seq (.w4 71567040967986806098 72271579998699289947 72276570080682999125 36925564839999193234) (.w4 72308095396687281515 72312599152563092845 5697605298692163882 72343633675731238267)))) (.seq (.seq (.w4 72348628220400401789 72359670928997485538 72380148319452822923 72384657296379890673) (.seq (.w4 7616139289712003382 72415917975327112603 72420686368278841005 95128186883293926) (.w4 72451968281544392107 72456715440177839145 48103500489532799974 72488240756282785211))) (.seq (.w4 72492744510096047549 38970200720105409130 72523723234981084619 72528773583929114061) (.seq (.w4 72539533988881907926 72559745572401216987 72564802651917942237 2851332258354037770) (.w4 72595844325849595371 72600831727773711817 5283276332014140638 72631846459713682939)))))) (.seq (.seq (.seq (.seq (.w4 72636860795575369213 72647901305165974498 72668378695621312011 72672889871571635185) (.seq (.w4 7616141488752036150 72704148351495601691 72708918943470585517 95130385923326694) (.w4 72740198657712881195 72744948015369583657 48103502688572832742 72776473331457752635))) (.seq (.w4 72780977085271014973 38970202919145441898 72812272399452634699 72817006155029315149) (.seq (.w4 8435797720453480518 72848531472646831707 3452564973287115901 72863753717091827298) (.w4 72884560544694697579 72889064301498487361 72899780315089617530 72920102330808041083)))) (.seq (.seq (.w4 7487790789171085565 2139766266029571714 72956618688721747595 43984962442179673741) (.seq (.w4 4580219941213339282 72992161093081267867 7487791338931125909 73007866706152815842) (.w4 73028136697395314347 44471351752266645165 8516864163026206386 73064705908211351227))) (.seq (.w4 73069209658464698045 5499452687567946098 73100734978417917643 73105238734359252045) (.seq (.w4 73116009378467430538 73136763088447635163 72808001433832787353 43581891686372868166) (.w4 73172299305750527723 2587876318752018301 73188001895165099762 73208822191632318203))))) (.seq (.seq (.seq (.w4 72880059577630722429 1185005344067059458 73244851265668284171 73249355018031890189) (.seq (.w4 47454988190551535102 73280608210479382299 73285384090022084381 959825912458511082) (.w4 73316411057860935467 73141269180658240805 43897145034688855858 73352938479158460219))) (.seq (.w4 73357442233388007229 73368480818999987674 73388967553581350731 73384464106416012969) (.seq (.w4 5643570349563871058 73424494631425572699 73429500381333585757 6562304948427445230) (.w4 73460481028529487723 73465529449394241389 73476783332817526790 73496803395155165051)))) (.seq (.seq (.w4 3848886686253350781 38564884450282209154 73532816317977100171 45894493080375820173) (.seq (.w4 48103508735932923794 73568597518723481499 71574018432479559581 3139011847958462370) (.w4 73605141982832394155 73609645737051979693 73620900170169188822 73640894943739412411))) (.seq (.w4 73645674812843786149 73656711195168476634 73676688170394222539 73681703883270553549) (.seq (.w4 73692956114943893510 73713229200653189083 3848888335520792541 38564886099562233826) (.w4 73748989100103466987 73753762027048042477 38970210340905552490 73785269410409381883))))))))
def a7 : List (Nat × Nat) := [(7721,2109519168511405015395448339595284),(7730,1035923583283822759),(7822,348491517920323367223558948751904299237440),(7929,23386869881260402104701510696981746220739011616797),(7942,5192928280497496741347047503003712),(7946,23386869869010236895547726012300260353195356004381),(8091,2765597332846751528819917882086611749517500445),(8106,9298276029015390167104),(8118,474342074306823709267343772682350627319612692136360137819130020983728870005940288),(8191,862823206368036434090275786126923329807500681326936310259207673028637)]
def s8 := carry4 8 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 8 (evenMask 3565) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

def p8 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73789791098504511485 73801033160158218550 73821316416467009547 73825820172338626265) (.seq (.w4 73836545255433716634 73857076315800371227 73861849240288133149 71423150080377373366) (.w4 73893120162386837547 73897878312278851629 73909119551221401910 73929403632157622331))) (.seq (.w4 9028029554198074305 73944964248764285642 73964911743334514763 73969936455858683981) (.seq (.w4 73981195149766427094 74000940265477668955 74005965529863192669 38970212265065599858) (.w4 74036984180783612011 45894496928666517613 74053027618802794610 74073264147492143227)))) (.seq (.seq (.w4 3848891084303007869 38564888848362274946 74109029474039398539 1642127541809217677) (.seq (.w4 8327215243569531718 74145295763908493467 43966957114628538525 37132744716618433938) (.w4 74181329441675968683 73015174984426065013 8408786568129446066 74217087827556073659))) (.seq (.w4 74222139959164567741 74233168167934232970 74253665279118311627 40787416602352320717) (.seq (.w4 74179356076008177874 74289694351003123931 40111876933154537693 74305369591841194210) (.w4 74325157655558127851 74330227174798557421 8435809265413656146 74361752492768395515))))) (.seq (.seq (.seq (.w4 8352492912826385021 74376989580255461634 74397781564178727179 74402285322722115181) (.seq (.w4 74413338403879649806 74433592799632982299 74438314392475173149 4526685613496090918) (.w4 74469839708357296427 74474343462233997613 7589133634988019314 74505868782395883835))) (.seq (.w4 74510372536242700605 37700201018467172386 74541897854551753035 43795823354632227909) (.seq (.w4 7616155782512279890 74577398543913484635 74582430682216943517 3499865997975617578) (.w4 74613394149427282283 74618459750164365677 74629706486758900182 74649981086038393211)))) (.seq (.seq (.w4 44426328126916428157 40537469883230617986 74685732599970824587 74690517897913845441) (.seq (.w4 74701236383939199038 74721767444305838491 74726546965813035421 74737781882705822390) (.w4 74757517995863081387 74762576037698896301 74773295352370823218 74794101355346297275))) (.seq (.w4 2632924684625907069 2094744563516066302 74829560815520219595 5470192724749324157) (.seq (.w4 74845892875341693394 74866159499240702427 47416719924669481437 37619138973974561250) (.w4 74901673316424253931 74906692327499923949 74917424353069892474 74938217643054891515)))))) (.seq (.seq (.seq (.seq (.w4 74942721399320248829 37177786760252229954 74974246714949665291 43975970638287077545) (.seq (.w4 8327727822196867602 75009734556158951963 75014779545004543093 1058918298500857898) (.w4 75046304862539252267 75050808613000217133 74124791918172701874 75082097058519351867))) (.seq (.w4 38853496079680061 653594881797554754 75118363002105135691 75122866760701463625) (.seq (.w4 37438996913039753450 75154153690488799835 75059816636816851549 1058919398020907618) (.w4 75190421150126735979 43777813900051120749 5841734299550646898 75226450218191585915)))) (.seq (.seq (.w4 75230953974208430717 37375947342896578778 75262479294047879819 9100097319054115469) (.seq (.w4 75278001769716548242 75297940880510583451 75303012116268876445 2923410743272277394) (.w4 75334032143535997611 75339041192095285673 4418606094439285206 75370042867334677179))) (.seq (.w4 75375070263994252969 48103522754813132946 75406565276357133003 75411099331947430605) (.seq (.w4 75422133106877794614 75442075859804127963 75447128407792176401 75458357823127045714) (.w4 75478366134434169579 3848901806736033473 38564899568682435314 75514152557860782843))))) (.seq (.seq (.seq (.w4 75519186549433205501 73927164117675540906 75550432868166697739 75555215623489093865) (.seq (.w4 7616163479152363830 75586473622376710939 75591244695388060713 48103524404093156326) (.w4 75622770008863179563 75627273767287017373 6003875362313749174 75658516166853428027))) (.seq (.w4 1723204154881770301 75674032870083396014 75694828152868733771 43777817747919734149) (.seq (.w4 48003923700188332266 75730572934682674011 75708339383006686717 38772067075701490018) (.w4 75766357433914655595 44651516625515991725 8192625880735826654 75802342456445010811)))) (.seq (.seq (.w4 75807419122468553597 37267610881697399530 75838658363446690699 46452957026489486729) (.seq (.w4 3265471284606026278 75874437227533206427 55586257347474641825 38564635617195330386) (.w4 75910717744804955051 62783009826916297981 38582771924058653370 75946743998621320123))) (.seq (.w4 47002397007490076437 46112697386133242494 75982543068211610571 75987564482263811021) (.seq (.w4 7228857209758551470 76018803104699024347 48065247069273347073 47220576091242381902) (.w4 76054875334002246635 41471977487884125165 38330616455703170478 76090859600033776635))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46957362110697589325 38249427486318135850 76126623413757969419 45732383284897534061) (.seq (.w4 37934179773011870302 76162922415956067355 62710954154962218345 5859528933230120366) (.w4 76198945785707136043 43084267255715102881 8255423937625590294 76234709804816958523))) (.seq (.w4 62954149084839301253 38267434463132533322 76270727469845349451 62665918983469027685) (.seq (.w4 8633701429878342266 76306767400626455643 453194005541045001 76322818329068602466) (.w4 76343075336162018411 76347855203129918573 3643727267687711310 76378824992881280123)))) (.seq (.seq (.w4 76374877075677152269 39195190348749898882 76415125575466910859 76419913346837677197) (.seq (.w4 1635145610823615102 76450881145601688731 7902148893128527717 5336770527867306518) (.w4 76486885272330601643 76491971488720882209 39105098977316307002 76522920872532673723))) (.seq (.w4 47416732569422824637 1887592174897201622 76559002444317754571 47921136002638054605) (.seq (.w4 7715005657537973782 76595266469948982491 40427146499582085961 76611074062723991350) (.w4 76631298357434942699 76636087776010570257 38519655352461299266 76667076740470441211))))) (.seq (.seq (.seq (.w4 5992624298151117925 37366663960148739330 76703642165804434699 38184354711728816249) (.seq (.w4 38979240080320643218 76739374302782719259 76681124597111980669 6580344635897283158) (.w4 76775700309579826475 76780204068054008917 38321715084484559574 76811503296705627451))) (.seq (.w4 76816233138034083133 37835318421990803554 76847470589855302987 39967781259724998389) (.seq (.w4 39222435559718652658 76883241826886255963 41057652646158828893 39240232529805838278) (.w4 76919816599386621291 7722008479267056817 3949958848242926210 76955845669193680251)))) (.seq (.seq (.w4 47578865458583703073 248057266590057002 76991346086266439051 48209369676936152137) (.seq (.w4 3265151464228405986 77027361410306966939 45110893408208323997 38339191065908480362) (.w4 77063356193457210795 76086651922390713781 7660643741105800182 77099664199405176251))) (.seq (.w4 43777828470342845885 46590326474256830186 77135700005812864459 75915515686580128585) (.seq (.w4 76745882984413807286 77172020100640441819 77176523856675079549 1202483043693904462) (.w4 77208049172403095019 44912736401407872969 337828886319335366 77243537013894972923)))))) (.seq (.seq (.seq (.seq (.w4 3848915273591326205 13845209532991942 77279801931038098955 77284611072697567949) (.seq (.w4 43383503024043213422 77315602785554826779 77320640142152844825 74178818827317284150) (.w4 77352165463790093867 77356669218437497777 38564913862442617450 77387897393072211515))) (.seq (.w4 77392698286228638537 76205744736187597698 77423921173571470923 4137147021937887865) (.seq (.w4 38321720032324619590 77459715772885141083 2272657053355102117 77385898188881151174) (.w4 77496276799936693867 77500785506033355069 38429806973141533578 77531776456829077115)))) (.seq (.seq (.w4 76221763482236520061 41717166695164806050 77567792544952256139 2966212218638861965) (.seq (.w4 37529087597427441950 77603828143251162779 62792029945391239829 5904542183440925446) (.w4 77640127147205101227 8712805894869780141 77655938519551346354 77675850554871547579))) (.seq (.w4 77680930861320244661 563008455398264538 77712156153944901323 77716959933025747145) (.seq (.w4 7859083049968747106 77747921343053203163 40832479260145649373 2751719941153360234) (.w4 77784213885425977067 2146558735456421857 77799717531955380298 77819958458669238011))))) (.seq (.seq (.seq (.w4 3056286135372498629 38357751853023659442 77856038726600394507 7947195605550648525) (.seq (.w4 39177407260085079114 77892047661543098139 44345288069006247413 9075058591501520830) (.w4 77928105389663094571 41544049375659705813 9075101266298671038 77964134186500654907))) (.seq (.w4 41625114443830297677 9075085529540595646 78000156730215532363 78005192508603371449) (.seq (.w4 5886799639204479966 78036132271609775963 2876143801385896149 38204090155252189294) (.w4 78072158246928549739 42579878389393688429 37772025516247630342 78108246005029439355)))) (.seq (.seq (.w4 78113279728314761973 78124535325771304186 78144500549966530443 46597089806430537613) (.seq (.w4 158222218867638890 78180300716427610011 78158316270227589021 2121532171659133850) (.w4 78216558143970379691 6226823298536965065 7444466561012599558 78252659092166969275))) (.seq (.w4 9154163331214641085 6562341782347973458 78288614088777041867 40940569778399774397) (.seq (.w4 3247689982704239286 78324399687576225755 2146562858994648757 7651945229813957562) (.w4 78360706038244214763 3182391049955084269 734118303243322338 78396704465576167419))))))))
def a8 : List (Nat × Nat) := [(8235,122606016749719),(8400,2854842505331484856647264501344808787280994333),(8403,9372081032902877388864),(8406,20771662175345689523722668780183257100),(8407,140200283398279),(8408,119860996235415),(8410,8597218685572844019776),(8411,1153058408100192409),(8412,1153058409375260853),(8414,77077913389547957291139136),(8417,72846451632925931600207936),(8418,609139345890729513164781961280),(8419,8449599694789079048340),(8420,9002826357370692771973),(8421,611613714479808696425225699392),(8422,4612231016108263841833),(8423,11363446580124294815749),(8424,77380661434359819808759998),(8425,8302003211553459085454),(8426,9445881518900374888623),(8427,9445881518898898493599),(8429,8523224525002509721750),(8430,8080529691030267969695),(8431,107599010100150317097525289),(8432,66196437098685651227934867),(8433,69219342060641019810316436),(8438,38387859393796449086332969),(8439,5192913426427758939837248828547136),(8440,77380661420831975945986214),(8441,93091752492637402219913241),(8444,4056957347136148412574527688589376),(8445,115457101795697490987040815),(8446,69218973125754594931179671),(8448,314474553374898512569215295513),(8449,316949224417018738591285026857),(8450,1032480683002407257575711481892),(8452,316949224416915137657913647129),(8453,1032474637598514405937420468244),(8454,316950433379731818827622031396),(8455,619044377398982378124349751446),(8456,1042384203169012764393597018137),(8457,314474553374970578959346368553),(8459,316949224416987190853435277353),(8460,609136019573621938838140313747),(8461,2596448044913134018995615749709860),(8462,2576165636215697025879128953561108),(8463,2454463748535957978315108068392985),(8464,5172628525225853167301877862547615),(8465,7627027848889832946152762925293588),(8468,95792573322713277776055921531840648806707313701371910),(8471,20106967047813607796515049345271406612),(8477,8539213868240889503683769090211860),(8478,703177749821759100486475218961),(8481,36573843380487762640928793),(8482,8449451055107701768355),(8487,76473302878760407949074496),(8488,332154806985910816295921827758307105882176),(8489,911162558709718155408167010345),(8491,68009493737162027933245582),(8493,68009493665100585067724940),(8494,73752924596188818339176653),(8496,76473782476092476851970207),(8498,77380587606848379545034939),(8499,9408965508355698647199),(8500,77078245412924685926391967),(8501,316949224232335099782838460457),(8503,8670699385204566581380),(8504,21270224108095972273591963236167876620),(8506,2576165635307489884034527438077960),(8507,69219378958627268694425664),(8509,65288783476248604302254213),(8510,1139541563380900010),(8511,9445854489603344892057),(8513,13134568226422339960868),(8516,604183656060510382628975837316),(8518,75566940622992358600171683),(8519,1053970421212012706),(8526,59155838735751450050975967291634393124),(8527,332153809801245133780222947399114811285568),(8529,40546119355551493870298146074824581184),(8531,77078097771412606294417558),(8532,77078097843478997499240614),(8534,9408924974860211806371),(8536,1139532766214004890),(8537,77380661420849020523700383),(8539,21270102383925672287884942760160411693),(8540,347127231130464300267709311709677547053120),(8541,8707908163813707907253),(8544,33616656468992494151037487620801666138403664396336),(8545,93089501958330813612531737),(8547,114852565058368287218704413),(8548,1866199586674755434261962811482138),(8549,9445881518899301408958),(8550,7084360440961166712877),(8552,475423684624298379156738539549),(8553,74356870835014338048549023),(8554,8449437547608159846548),(8555,742782159118918524737708859409),(8557,5050904368831724290459096151277632),(8560,102762089264516542685945907),(8563,4340930889232621551333233514299456),(8564,19275996696640531701647440457480159268),(8565,1148520721666203798),(8567,9150449850654640308281),(8569,116560313131125),(8571,8855464081655788470313),(8572,4990002658265853808806547877462162),(8573,9408965508355295994015),(8576,8892393618949313044681),(8577,77380661420849020926615742),(8579,5192913426427427047078103526457408),(8581,5050929127934778341952800561348672),(8583,2596462899286431422987222890315807),(8585,77380661420850671267471519),(8593,93091568025198314593263651),(8595,40878426376773691225992922144663896219),(8598,9445872513899808170197),(8599,114852565098913880487723037),(8600,8539211392361696462207150471946276),(8601,93393504332190744481923084),(8602,42540468496118414086052345738079469632),(8606,5050896936958883042374002310291520),(8608,871548477747684348346891501597),(8612,2596462902611124838731213818896422),(8614,106390194929471083088748576),(8615,7748474783604803838099),(8616,93091014622876103306788905),(8617,604186074244249558057103949956),(8625,911162558709700141010798616624),(8627,113643749955257345164107832),(8629,93090424327064095132254237),(8632,1012692983711017308668288999430),(8633,55314813328458444975554705),(8635,115457138711704185225273406),(8636,93089501971846010541154309),(8638,9003002018649834406021),(8639,113643749955246898192777257),(8640,9003074086690508021829),(8643,2576165636216287434305869911097392),(8644,1052284700763003992433683193897),(8646,40878406104267607925539566439303020706),(8647,74355948493305953431838873),(8648,31903540917566816887261900301148405764),(8649,118784045615110689940094980),(8650,119690740169003636523368512),(8651,122410823263136552166457408),(8652,117575119984678035467632704),(8653,119992971434725319114801156),(8654,980506543575207801034797219885),(8655,31903622057108751955800590879022956548),(8656,312053984711514371092420129941956075943289924788207620),(8657,31903622086822940045106516326468812806),(8658,261357629193750093020436246909436800901126),(8659,2576165636215955334359151450251293),(8661,9002984002600916394131),(8663,261357961541284146686543988055491012321286),(8664,113643713061760951407542297),(8665,8855301917435660869696),(8666,107598862526197727421300772),(8668,67405289005207802298335368),(8670,1004389588792467602),(8671,930967483902603385389214793753),(8680,174245675710953281032486140826858020904980),(8681,9076640358012074320025),(8682,113643713061770297256353817),(8683,314473343563581119414774521885),(8684,9076820505846466666646),(8685,75264709168100797142466713),(8686,73752592536779443454714057),(8688,633901773896640341067643224128),(8690,55617339926760383057109128),(8692,316949223642151882163797532701),(8693,9445881521097653280927),(8695,982982421993355391379007774726),(8696,77380661434357068680585391),(8697,4949472510447811748475113492250756),(8698,9335151503315465085075),(8700,5192923331761277674026133292318784),(8701,9224371956933029716122),(8703,9445872510601273286875)]
def s9 := carry4 8 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 8 (evenMask 3565) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

def p9 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48164344403010028705 4400353170804327138 78432737798082693131 78437541373054045925) (.seq (.w4 78448790444511741122 78468477009347119131 7902164282330336985 78484244540548860034) (.w4 78504789137741744171 78455556319374247245 5877796563147686422 78541124836803119163))) (.seq (.w4 78545628588758304829 38402793003300028758 78576556392900102219 78563643260217348357) (.seq (.w4 38555905563747551458 78612589173536884827 42994213678349568321 770715410349556246) (.w4 78648958198510946411 78653715806800349277 38033499002093060610 78685241124445653115)))) (.seq (.seq (.w4 78689744874189391997 38249672059086831958 78720714388960610443 1434997145665801469) (.seq (.w4 78736489412966616618 78756990168037755035 4839718734595917961 39168406932830422994) (.w4 78792775285675296939 42525840695554212709 38330737677019547826 78829095520152225979))) (.seq (.w4 41787250629479270589 5283200534794093122 78865081919226415307 78869890236383232529) (.seq (.w4 37177550434200324946 78901187198986651867 78905919307766859997 77520472708488250026) (.w4 78937444627561744619 78941948379627030765 37880378332766159530 78973473695175182587))))) (.seq (.seq (.seq (.w4 78977977453891044705 38970250198506146658 79008910684531624203 79014006523741112505) (.seq (.w4 75854731421550544978 79044951161721489691 79050035593117731101 3031524347460076442) (.w4 79081015557573740843 79077057465900353257 38934213017717312354 79117500306935679291))) (.seq (.w4 48146335502095911229 7075735578524663862 79153309409046333771 78950957228158126413) (.seq (.w4 40933551011615606058 79189341298541889883 78329460754452074061 38474851147131520362) (.w4 79225113290909845867 76023618020162962369 8832142388142949094 79261144149383612795)))) (.seq (.seq (.w4 76852280624712811701 38528878674623480494 79297414838978513291 77131504078213121445) (.seq (.w4 38357754670608171030 79333205590906931611 47930164367456504221 36898577877262271702) (.w4 79369195424896944555 76221777501409805365 5859767664878961226 79405261536517851579))) (.seq (.w4 76600080144918663369 5346358681750342486 79441537517469469131 78914930628047425553) (.seq (.w4 37267874970858292522 79477558892920211931 79482384458019277109 7426918424226185374) (.w4 79513370192797403627 79518413529974867037 38907183998274767266 79549385520801024507)))))) (.seq (.seq (.seq (.seq (.w4 79554442600172520529 7886409968475079642 79585655041176537611 39526449386626501333) (.seq (.w4 1914069995620287378 79621682602155084315 570312884834010365 5579981881640617390) (.w4 79658019326713825835 76068657312700305077 79673492328858666302 79693947381013449275))) (.seq (.w4 76194758379348724173 5877805634187856450 79729776483589851723 79716573562831406085) (.seq (.w4 43771088844436179538 79765987657743239771 273076410838157105 39195436227234794082) (.w4 79801824731899005547 79806646107567295845 44455063554559459966 79837570816992774779)))) (.seq (.seq (.w4 79815653579212753533 37898130154207480450 79873603320355654283 44903749540618996365) (.seq (.w4 7507512214248360242 79909660709129718427 38184379171773647509 6931052149141818990) (.w4 79945941912848075435 570315358570056133 79961468511682724934 79981731289059986107))) (.seq (.w4 79986791462879398589 38195638759238535818 80017999987926534859 2876158922104504701) (.seq (.w4 80033526105724848850 80054345852323007195 80058849610606349021 1464279854811580974) (.w4 80090374924001774315 6334923985685055741 44464093293819366130 80126127129639422715))))) (.seq (.seq (.seq (.w4 80130907752516324093 44500679337077263662 80161846620290976523 80166936826556992997) (.seq (.w4 80177631604362838114 80197857687691758363 63395532086973860637 8615998055949175586) (.w4 80233889439650319147 80238994967951084333 41032908448641992474 80269952733848701755))) (.seq (.w4 39994828973153225533 38069540168712227650 80306528812782488395 55271039183517682509) (.seq (.w4 6562357450508241746 80341966278706236251 79968779812757343069 80357747895519054494) (.w4 80378038712595024747 5182004675532327789 80393777036137499506 80414049848710564731)))) (.seq (.seq (.w4 80419140327857490813 40141197096822654154 80450356616015022987 80455169401748721321) (.seq (.w4 80465870570465952698 80486694714741525403 43471609534143040413 80501911462114921378) (.w4 80522723789125618603 80527227545546657021 1347190731293230498 80558193898975038395))) (.seq (.w4 80563256612769532861 80573948371594510762 80594645320778025931 80599285686919793613) (.seq (.w4 40987875201168343886 80630508984896490459 39994831719500647389 38105571714531232738) (.w4 80666518196866681835 80671343833142546641 38069543192392258214 80702845580014160891))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55271042207174659069 6562360474188286978 80738283045937908747 80347085205113441293) (.seq (.w4 959877864817069074 80774908328017038363 80779431046292999197 80790076760938905698) (.w4 80810671867857898539 80815460118198783021 80826718604411929554 80846960768098405435))) (.seq (.w4 39994833370645564477 75692615853845417026 80883014508799495243 80887518259909528653) (.seq (.w4 8616003278669235994 80918427031043214427 80923547332066970717 6562362123468293934) (.w4 80954809802042805355 80959576408249371757 77602142920490487474 80991062555884686459)))) (.seq (.seq (.w4 39994834472652276721 47644198474101984386 81026806235796769931 81031634549635058829) (.seq (.w4 1392230575886975498 81063159869618162843 81067663624031210601 41032914770882071394) (.w4 81098571016148520107 78743806488733846701 1392231125647001942 81135217876143344827))) (.seq (.w4 62738013685763277949 81150962315719231258 81171246879322836171 6334932227482472041) (.seq (.w4 43509887144238680618 81206673487569259739 6217838916483189981 725699205436181730) (.w4 81242687166305438955 43156363330956070125 75692618877525462258 81279334298996083963))))) (.seq (.seq (.seq (.w4 81283838053343071485 47644200673141984098 81315348117353303307 81319867124857212173) (.seq (.w4 3283744618422616586 81351392442569624859 81355896194493353245 5868811079413302942) (.w4 81387091525947788587 81391925271121922361 40987881248528402794 81423431278517194043))) (.seq (.w4 81427954340618079549 5337386873143575878 81459479655957040459 43399559364384426741) (.seq (.w4 5814768708524870994 81494940697377279323 8929008091111132509 81510689191402311010) (.w4 81531537800161824107 81536041558717762301 5868812453813322574 81567000215564750203)))) (.seq (.seq (.w4 6217841660761771389 81583062688878988674 81603266919414271371 81608099699981847949) (.seq (.w4 75854751212910840014 81639625020021050779 81644128772436037021 1392235248847063310) (.w4 81675031768485498283 81680157846284307885 6562367895948379018 81711372551930940859))) (.seq (.w4 43156366908649147837 75845744838296110750 81747153271640985035 81752215987572477389) (.seq (.w4 81763156371327304202 81783741307555581403 81788245057331301853 95199655684359054) (.w4 81819770379657448939 453236064205442541 81834945753251729302 81855465200026815995)))))) (.seq (.seq (.seq (.seq (.w4 2587942562281328125 77106722222520533130 81891516536852745739 6857355286456602125) (.seq (.w4 6075377840783494966 81927836634802982427 81932361349604871709 7111526262720299626) (.w4 81963290731956309547 81968390421504362649 3040526667801857554 81999304271108148795))) (.seq (.w4 62738020285007299473 1914623118829045530 82035369079280406091 82040448560919741181) (.seq (.w4 82051707323854786102 82071943298447740507 82076477634629601965 78051889493243216558) (.w4 82108002679780445803 82112506704713483005 82123765605091675702 82143772748052336251)))) (.seq (.seq (.w4 82148535776669091149 5427181307766391478 82179495120715550347 82184564852899204377) (.seq (.w4 79628202139387314254 82215529898591817371 7289703322059837085 76593320317516906554) (.w4 82251550657499795115 82256622996697124753 79637200542553231526 82287561106045177531))) (.seq (.w4 570333225936521205 82303331521958642606 82323841687316238027 44705609850880822989) (.seq (.w4 38564913587854116962 82359580144181612251 76573081089034963857 82357672960020318634) (.w4 82395665570706132715 82400739279559233261 82411969043225248450 82431682135660334843))))) (.seq (.seq (.seq (.w4 82436768351841455869 42275918713476499610 82467965675781656331 76987413081953667261) (.seq (.w4 7688225746517397266 82503695062029471515 8037303057398385357 7030748579434988886) (.w4 82539788313179098923 78608709492941816997 8021509092657742322 82576032481793969979))) (.seq (.w4 9064124323973041989 82591547535756529474 82612077082189139787 47245642237851485897) (.seq (.w4 38978976060434940422 82648097493222068059 71538058902900068029 38456867878746358698) (.w4 82683862407487590251 38184400339196461629 82699602040982473062 82720154266946932603)))) (.seq (.seq (.w4 76924364608698093437 39177444368885613926 82756526248834011019 82761029998530039693) (.seq (.w4 8120620720065479602 82792217149963407259 47218622014317432733 38934250538767616298) (.w4 82828583703504654251 82670958560495275693 44473357504076450090 82864348688588902331))) (.seq (.w4 82869117216678514621 44491693028702833970 82900341199458701259 77455790737455878093) (.seq (.w4 82916105982267245942 82936079383700606939 82706988177518006237 39123402822637195170) (.w4 82972700680425476075 82977204430222692333 38934251913167651510 83008390759149899771))))))))
def a9 : List (Nat × Nat) := [(8705,9445881518898898518175),(8707,959369535638675603),(8711,69521536640072576857587776),(8714,275402448312138339711764898830448052535563433118400544),(8725,9408960992110882250911),(8726,1148548761561522335),(8727,114852675792889672457035836),(8731,115154464449364470646194212),(8740,9150449850648734670889),(8742,9150449835255571882025),(8743,2596457951153642117192309507751977),(8746,107598678076773038303813667),(8755,959367338091905177),(8757,38219868896401744511871888273024532544),(8758,1035923583082487973),(8772,4888645091397494610434392639717440),(8774,328071418582889270433239000532338431017024),(8777,7859155249146572734611),(8780,9224214310601817841811),(8782,9076653868811761737881),(8784,41211057817521296332866571606542188694),(8785,475417942300428683963161165888),(8786,314474553374898494975754084377),(8788,1153061707037728927),(8789,77380439798680568880078912),(8791,959366236768223379),(8793,9445881522748665553071),(8794,1013428127954034847),(8795,1062975419295637667),(8796,8080516178030684700819),(8797,9445881501854320746662),(8798,8301940153461691785358),(8799,11363433064927097757721),(8800,8301940140816771170444),(8802,9335065931623809114271),(8803,633900564749441778207776309312),(8805,529898790189528997965482606656),(8806,13872523567109222342681),(8808,89464975272479896295907333),(8809,77380587593334280986951855),(8810,4949477460394469466589129159516224),(8811,113643713079786346107043881),(8812,316949224232560305053175750697),(8813,314473343563581119413298110484),(8814,314473344153732810186552541192),(8815,316951037916397073390828331046),(8816,2596448042191206034278148722704420),(8817,2596462903820050676357492522647564),(8818,7221171720672747523050174373732388),(8819,2190757759251544542238083415162916),(8820,2576165636215697066431320634621984),(8821,633900564638729770424037974080),(8823,75264340174670877924032576),(8825,557133773285230734776315617344),(8827,41875712499075806043293843117654122521),(8829,299617156656046264375061020697),(8831,316949224232519750116474003501),(8834,17539435910006384838847095419046292919232368025606),(8835,9445881518899099820191),(8836,9187586538681576890534),(8837,75566940623002805772656803),(8838,62870636590031125970256008),(8839,9445881520548568539289),(8841,8265006107077358100544),(8843,41210692575672458057522503815161880617),(8844,911162559226249511320274403376),(8846,21270224100672261600434472910594703407),(8847,9298240000218371203136),(8851,126033652911562740142997533),(8853,2596448043401755383550644528259113),(8854,42540468498605779365760336181708505152),(8855,9372026958916795441216),(8861,39216931961726102210179414443800461477),(8865,21559758653639136243092067315356755586064154140736),(8866,8744738587820166570048),(8868,5517095215960355067021190519463944),(8870,77379554481075717200412825),(8872,5111761502976382165565298107891846),(8873,5071211541165059919799789571948690),(8875,9445854496201354182809),(8893,2832505009636413917625052958874527224895406109),(9008,7084198277838201397261),(9012,102762089264516543424143389),(9013,9372026958916795473984),(9088,2495023615983104177628159079120916),(9089,7084198277838469980205),(9090,56498437030824416045660608086497591325),(9093,77078097843478997297914022),(9094,8855301881696700702761),(9099,340321916241021341732445908981154218991680),(9102,73752777004220180550230217),(9103,73753035317191153861075077),(9104,9002853380617724436613),(9107,6752296548333996155025),(9111,9150666030032280625216),(9113,9445881521098727080103),(9114,8855446067258890068032),(9118,348481049032778284546526331974859775877149),(9119,2832499568774893880194882416051970110651400256),(9121,1148519072331456659),(9122,6789226074075131273369),(9125,328071086336720222761702237165810038644800),(9126,9150666030032280854592),(9128,9445881510650413703327),(9129,77379554490087314501664913),(9134,9371954901322757546048),(9135,631423777865821340841691889728),(9136,9224362949183750267034),(9138,9371954901322757513280),(9140,139104663404628),(9141,8449599696438547390597),(9142,77380661416342669969711263),(9144,113643749955257345566507049),(9145,316949224232312580684653076509),(9157,309519165554687773018025074705),(9158,314474553374970552570798776361),(9159,2475644085467652608121301064473483588305731648),(9160,314474553374916509375270330409),(9162,742798179452144823471930949673),(9163,7084333385827291078697),(9164,911162558709686618663755817001),(9165,114852675792884723849388092),(9167,4787215707382171107095224584806464),(9170,5111771402567281864138860839272596),(9171,41211057817521296332866571606072541343),(9172,930969599854851628913524121641),(9173,8449622216635707891860),(9174,9076653869361651900579),(9175,77078245480481981489201319),(9176,113643749955250748093964313),(9179,74355948493304303963103382),(9189,347126400362934743418121286090037073698880),(9190,113643749955255695896289305),(9192,1153061708111470767),(9194,968378385771700377),(9196,1563332546366093679962930381313103066268968122475699429440),(9197,42540468354991738228856520681217794112),(9202,5172489874430295849110414931558464),(9204,2596457951153051749317211616411680),(9206,21270183535853053596031773025981685789),(9208,8449451059506755002531),(9215,23295403347610692184986883174926795710998082797632)]
def s10 := carry4 8 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 8 (evenMask 3565) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

def p10 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 300122747689013245 37673244292383902442 83044758819410448395 75897546370210072505) (.seq (.w4 2130827511962944182 83080447528558301211 79590498334822139413 2977513312881643554) (.w4 83116532057074995243 44057097551889076269 44716309853974184338 83152261713864855611))) (.seq (.w4 39013066246685724653 83168608552722796610 83188875107131101259 83193378864882290765) (.seq (.w4 78782103065421842118 83224904183342338139 83229407937969277677 3076593604203777074) (.w4 83260622643586568299 83265437009868229181 79340549968975775898 83296640033174491259)))) (.seq (.seq (.w4 82652947735425843517 8120625736618774658 83332647183560380555 1723262706458036477) (.seq (.w4 7030704049262300074 83368407974622171291 83373524222984064185 1518349232653616082) (.w4 83404751919163543723 77915161752072128317 761172062016278706 83440733159787499707))) (.seq (.w4 83445582369363067001 3121631249757520566 83476770068203475147 83481611441262054385) (.seq (.w4 83492572919357130606 83512556491652632795 83517640508364329181 63280715621932599786) (.w4 83548877621327728875 83553669582463209709 38456874750746428778 83585190985701953787))))) (.seq (.seq (.seq (.w4 83589698654332274505 44455361178833388906 83620925182326247691 4263295095119578485) (.seq (.w4 5121223574445527314 83657253044153389339 83661756800756912381 83673015421869361642) (.w4 83692659930212503851 83697785872655880241 83709013501284354134 83729021606433034555))) (.seq (.w4 83733814941947564349 38456876125146449258 83765299511553069387 83769844013816648013) (.seq (.w4 38934257960527761670 83800753882472288603 79059079081101660509 83817132053062619042) (.w4 83837044427151544683 46984442807162016109 83339115455878959474 83873427473189998971)))) (.seq (.seq (.w4 7487874352692331133 37421043606654718338 83909456547394785675 79752634248356204941) (.seq (.w4 7138845690812076434 83944894496762925467 83949989375848518045 83960937110148367078) (.w4 83981514693580329387 83986018447787332013 38934259609807769442 84017195426472169915))) (.seq (.w4 84022047519735583165 78412814218217539402 84052955461619716555 79059081002610364877) (.seq (.w4 84069335556355395490 84089601909286670811 84094105658718458333 82844356801310099146) (.w4 84125614213644325355 84130134735327629805 79691837337030758202 84161062812123304443)))))) (.seq (.seq (.seq (.seq (.w4 84166163807342465173 79169420055135817750 84197070649703961099 84202192874819570969) (.seq (.w4 3040572228944957346 84233718196849512987 84238221946653020701 84249480572252865158) (.w4 84269688580003238443 84274251020758716973 83582948514598881002 84305776340689392187))) (.seq (.w4 84310280094938319581 38934262083727806306 84341455424295440971 84346309166536364621) (.seq (.w4 79214457425809507690 84377834484479464027 84373331035094812965 8228415671915942498) (.w4 84413851324321534571 44453424212613042797 84429566283241883446 84449546831880426107)))) (.seq (.seq (.w4 76708205020762116733 83582949888998937218 84485921700127609483 84490425451747775117) (.seq (.w4 3121639221277657430 84521910365032977051 84526454523564429981 84420619969449836558) (.w4 84557979843975353003 84562483598231114253 84573727856972926154 84594008915872223931))) (.seq (.w4 84598512667444679357 6292123880929494378 84629401301830243019 84634541742029032433) (.seq (.w4 509552536922771186 84665718239617258203 84670570811232129757 84681513050569607530) (.w4 84701511191368995563 84688585487317504709 82943439841438634738 84738125203478582011))))) (.seq (.seq (.seq (.w4 84193189803186754245 45761722417381544706 84773804630680441611 84778658024872252173) (.seq (.w4 79169260488546468534 84809560199062000411 84814687101409596189 5868837467893698582) (.w4 84846212419089503019 273115171401798445 37141833555234426774 84882241488696283963))) (.seq (.w4 43777887846683922161 82628190066556441410 84917974794346074955 84922774314941715277) (.seq (.w4 3121642519837688714 84953944973653480283 84958803388997079901 38348799080009732914) (.w4 84989750017783403371 5182039864758798769 78746088012403086194 85026341217276957563)))) (.seq (.seq (.w4 83346515272117031805 85041493707280257922 85062371663565460363 85066890604816633085) (.seq (.w4 3121643619357722966 85098398465458344859 84976818882372998045 47734301802969863074) (.w4 85134428364254385067 85084905553086148029 79169427476895929266 85169848169272611771))) (.seq (.w4 85174977820378305469 5868840216693739542 85206503138058212299 85211006889979808037) (.seq (.w4 37718297056337873922 85241885353630143451 8460662317644550065 37132782650415551458) (.w4 85278561277038466027 40787500717789971841 5211315495737660402 85313952911996392443))))))) (.seq (.seq (.seq (.seq (.seq (.w4 85256043712199562237 38564974610923557890 85350317472380785675 85355123177306756109) (.seq (.w4 85365750681446516946 85386626438708499483 85391152251907361085 2130854175256252250) (.w4 85422677569220809771 85427181319015928877 85438387374519092954 85458346963717231675))) (.seq (.w4 5037928247584920637 7075807115869066306 85494106242950534219 85499239467604249853) (.seq (.w4 39934070272044208026 85530764780303455323 85535268539163513949 81916626273271941678) (.w4 85566146932001379435 85571297611402186365 85581914667479896882 85602801969613935739)))) (.seq (.seq (.w4 2732086337854542973 85618519883471819906 85638258814430123147 2876201798847992973) (.seq (.w4 83060541403264095378 85674881072717534363 85679384827099087101 38456890968666706894) (.w4 85710318263532164267 85715413894238603913 40762149106415995218 85746347610674992315))) (.seq (.w4 85751442970897042713 6003952603594886898 85782662894217499851 85787472042796024713) (.seq (.w4 85798410499866364214 85818629230211273947 85823501109797623005 43807168425502851330) (.w4 85855025879866578155 43976053649219294445 85870715758902678770 85890986784769348859))))) (.seq (.seq (.seq (.w4 85895559255857337597 85906502182329287558 85927084026389239051 82193600639674370501) (.seq (.w4 85942193704158511326 85963113645589304603 85967617397489964317 85978802149965824946) (.w4 85999114957274387755 43985061946260755757 37475108723819975986 86035171791827277115))) (.seq (.w4 86039675543236154685 86050581911163519106 86071122042501109067 86075704613479421261) (.seq (.w4 86086962483185992602 86106638810701010267 86111733687424685405 79204875525673616222) (.w4 86143259005085717867 86147762759146444141 37186879447188258894 86179288076740367739)))) (.seq (.seq (.w4 86183791833684674833 43807171174302879474 86215237230585353611 86120741710994380173) (.seq (.w4 38456895091866768786 86250985583421855131 86255849972811732381 79160428798921315510) (.w4 86287350761312654763 86291879049141439793 1842630671104607858 86323404364614112699))) (.seq (.w4 264119237690541389 86338847952740455874 86359059673698702795 86318901192379635149) (.seq (.w4 8192706695457052114 86395462508363814363 86399966260106663389 6003957551434973878) (.w4 86431410012711720427 86435995332448130541 37204896044737795254 86467520654619612667)))))) (.seq (.seq (.seq (.seq (.w4 86472024408876403697 75728687532145003518 86503523198048048651 1957474073644406285) (.seq (.w4 8805197344299456018 86539204552157206043 86544082552674354549 86555016817856627330) (.w4 86575607870309701163 86580111624109332013 2130863246296368822 86611275134180431419))) (.seq (.w4 86616140691756324413 37249933415411484982 86647666014116025931 86652169765493446221) (.seq (.w4 8616047259469875818 86683346678276331099 86688198837463193181 75728689181425028094) (.w4 86719716667499386475 44471456207606157257 8598033410720437874 86755746357873645179)))) (.seq (.seq (.w4 86760256981256935037 689683121843372894 86791134277054666379 86796286055967116701) (.seq (.w4 86807541034947352198 86827501583990429339 86832315127411545757 38339806174515168458) (.w4 86863811514618517163 86868344196947547821 38970310397227057894 86899540832159962811))) (.seq (.w4 86814301278466512573 78601987392967448258 86935301142185416395 40111973418094335693) (.seq (.w4 509570129243051730 86971927656683181787 86976431412668045021 86987360801561381482) (.w4 87007920792827762411 87012460487344166637 75728691655345062582 87043355986166978299))))) (.seq (.seq (.seq (.w4 42525903643075188357 37186886319188383490 87080014874404361995 87084518626533611277) (.seq (.w4 87095777183551865286 87116043946289174299 87120547702776829725 87131211419660189922) (.w4 87152069790894561067 87156576774873978669 6003963323915059894 87187731213592991547))) (.seq (.w4 87192605844049270589 43807178870942994162 87224043547175065419 9100188581272749741) (.seq (.w4 43978315931663112018 87259508638328461147 3848991692497374509 87275326607744458730) (.w4 87295807021856757611 87300693059709998957 38970313695787092586 87332218377597523835)))) (.seq (.seq (.w4 87336722129466201981 75728694129265101822 87367611041029724043 40877588653377605085) (.seq (.w4 38564990279083792274 87404188013316708251 87264665090163251101 87419696813806884770) (.w4 87439651386483185579 87444809350148541425 7616254189553715510 87475960765127759803))) (.seq (.w4 87480838417305343933 43807181069983040410 87512273923343554507 87516867493456287693) (.seq (.w4 87527801209372935894 87548392808882804699 87552896562994386909 87221882027594646394) (.w4 87584421881071704043 87588925637204416493 38564352974669103846 87619828356937324539))))))))
def a10 : List (Nat × Nat) := [(9220,41211017344319929134442813040150904980),(9230,604186074244204517661709992084),(9255,107598567378292546055020585),(9261,17074893763638345488140645993282899601589750609401590610706436),(9262,7084261346376201543705),(9283,8634058123377909055552),(9285,343045172178530189379176472665335690051718),(9420,191585237431709892162800831303684706587513367854129181),(9514,23386869803675523945654398352500560973230873321501),(9515,2596448044911289128411064365793316),(9516,72846525419916520425087040),(9725,2854842513473817639595235215222188798424645677),(9727,9445881518899099820215)]
def s11 := carry4 8 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 8 (evenMask 3565) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

def p11 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44795722250488420349 87635599940706501098 87656480024669362187 87660983778919880717) (.seq (.w4 3716138561530891890 87691877910800668699 43976067670928543013 40537569389792106530) (.w4 87728448011139979307 87624955529303726125 87743700969018267698 87764567238011689019))) (.seq (.w4 87769070994369321021 38970317269227145834 87800210867346380875 87796092866968422061) (.seq (.w4 38456907186586949714 87836001139063691355 79239253849891706973 87852388105747054730) (.w4 87872000725417105515 87859143814426694833 38456907736346957938 87908058733105813627)))) (.seq (.seq (.w4 43976069317336537213 37177885717053703794 87944046845638121611 87949216356248623245) (.seq (.w4 4950124859447198338 87980100590387763355 87985245427947818053 87933454067279239326) (.w4 88016770743748696235 88021274500532011977 88032466463752061894 88052694058909472955))) (.seq (.w4 88057303572430980781 75791750021648384938 88088828887330625739 88093332644320024781) (.seq (.w4 38456909385626960038 88124231515232180443 88129361713344321757 87600188794373817242) (.w4 88160266769280964843 88165390785195560005 88176288288390135842 88196602809044605179))))) (.seq (.seq (.seq (.w4 88201419860026870869 88212075330292056238 88232944902785898763 88237448931925838921) (.seq (.w4 38456910485146990794 88268595124224825627 88273478003824826633 88284132374578333994) (.w4 88304627013622339883 88309507075682900269 5310417777460156650 88341032390905993531))) (.seq (.w4 88345536147622725293 38564997700843882066 88376433094379608395 40787524354564725069) (.seq (.w4 85717686074292981010 88412446154640496987 88417594291420662901 88428512819842781146) (.w4 88449113218161482091 88453623360721295725 88464236845984532050 88484767081717471611)))) (.seq (.seq (.w4 88489652430417729917 88500570276445962982 88520542991064144267 88525681507117584285) (.seq (.w4 75728703200305256682 88556891191477180827 88561710574397069725 8553011433326905330) (.w4 88593126011443517867 2182669999826835885 88608383301430712754 88628872717130701243))) (.seq (.w4 88552703926515046845 2995570042911721866 88664682918160013771 45525313364502531149) (.seq (.w4 88680720308865225406 88701323112347769307 88705826866548480477 88716438425131981034) (.w4 88736984535064025579 88741855935591127533 38456914333467019882 88773381256155142651)))))) (.seq (.seq (.seq (.seq (.w4 88777885009749755585 87600193742213913002 88809067074276203019 88813914082309327857) (.seq (.w4 75728705399345289450 88844802164253694491 3849003787217555357 38565001549163960866) (.w4 88880836252674464299 88768878632860686893 38970325790507309618 88917497538808551995))) (.seq (.w4 88922001295069190717 38565002098923932266 88952888555316877899 43985084490983427997) (.seq (.w4 88968675119932021162 88989442781457062491 88994059441804149705 38970326615147300890) (.w4 89024969170356443755 89030088513703120841 74179468776809841030 89061613828546140795)))) (.seq (.seq (.w4 89066117585579580029 7589244961389713870 89097642903250049675 43777920007644420689) (.seq (.w4 5310423824820247186 89133671970189777563 89138175729400041373 38456917357147080274) (.w4 89169066628842953387 89174204798353578669 87600196765893936026 89205383841507875515))) (.seq (.w4 89210233873136655037 9192212999208600414 89241089583225674443 89246262944320494277) (.seq (.w4 806435657536651958 89277400615402773211 89282292014370803193 7030800256875760470) (.w4 89313180373818186475 7487915859572951293 89328902960600488690 89349846401447271163))))) (.seq (.seq (.seq (.w4 8929068010391235965 89364966941993638658 89385875473679686411 1723308886298722941) (.seq (.w4 36970645161331563282 89421904547514850075 89426408304591785033 38456913302714742986) (.w4 89457297005011442475 89462437373552139053 5310426573620288222 89493962691605863227))) (.seq (.w4 89498466448377158437 89509392742112692534 89529902430071462731 45525319960822549449) (.seq (.w4 89491573987955576614 89566020832952228699 89570524589219158877 9138413208087708342) (.w4 89601382638968544107 38634813078530988909 89617468481656981810 89638078979070139259)))) (.seq (.seq (.w4 89642582733044358013 38348834814410245086 89673473220141554571 89660597409375079409) (.seq (.w4 39105439826688514962 89709745355799829403 49011107444620019957 38574015345538761014) (.w4 89745527378318891947 48191452587328576429 1392216282743325302 89781533085570079675))) (.seq (.w4 47461869722557258685 37051181845468548202 89817821919977839563 81878378347670835153) (.seq (.w4 39636865682238213370 89853874219059944411 77050519824126216113 5283407999536070754) (.w4 89889893807671122923 43192458098672701401 8615454966488632882 89925691292258573307))))))) (.seq (.seq (.seq (.seq (.seq (.w4 399254714319111049 8615417720534339314 89961720089279110155 77897197376988515721) (.seq (.w4 6769247400108100542 89997734798545296411 77906204851013700449 6769504891989527486) (.w4 90033777681282276395 77960248321420069385 8615810314911222718 90069792394821409851))) (.seq (.w4 77978262994914923573 6769505235591105470 90105821190986832971 78320536841365522145) (.seq (.w4 8615995307746790334 90141864074439990363 78230465123803500821 6201482822718194838) (.w4 90177845595080924267 89984860426002537493 6625481650584030078 90213906484086086779)))) (.seq (.seq (.w4 77924220898782250793 6625389635206777726 90249935280403553419 90083940167560502325) (.seq (.w4 6625482406502468478 90285964078129781915 90291106025305835357 6769546673448160126) (.w4 90321992875160804523 89750674346670857229 38565012819244113898 90358660414586395835))) (.seq (.w4 90363164170944027837 1392301769808036750 90394289198123359435 90381178847354461361) (.seq (.w4 90410068549735193810 90430325831706516699 90435222312580324573 38456927252827247410) (.w4 90466117610087554283 90471251389617836049 37907488373168014134 90502375385569860859))))) (.seq (.seq (.seq (.w4 83616773026928696573 38348841411530366210 90538414009454075147 43741902202756963597) (.seq (.w4 1104072768056368402 90574429818516053275 89345352307459267849 79160461784521809186) (.w4 90610863922961620267 90615367677257731997 75728719143345491578 90646848877005806907))) (.seq (.w4 90651396746268941629 2977571037682500418 90682522875368480075 90687425816168799565) (.seq (.w4 7373084548876110118 90718951138693127515 90714447693614979837 6724566477414767970) (.w4 90754914514787016043 90759483963975441773 90770740593101243690 90790629538677300603)))) (.seq (.seq (.w4 89399397149221625213 90464498498501774970 90827026465935236491 90831542108651548093) (.seq (.w4 90797765145807162282 90862396999088643483 90867571180550528233 41032989538243216194) (.w4 90898693870031379883 7487927951536951165 90914214009992289714 90935125564909591995))) (.seq (.w4 570399201532052093 90950251603106367818 90971154637074898379 1435090604867191549) (.seq (.w4 90464499872901799378 91007182889265831387 570399748438364029 6724568539015847394) (.w4 91043212712216272363 91047716540045329149 37177909631614093518 91079241857177918971)))))) (.seq (.seq (.seq (.seq (.w4 91083745611416357961 91095004507934703630 91114625103851855371 91119774683843267273) (.seq (.w4 91130965135234826338 91151231556896595483 91155803755217460765 6562440189389475754) (.w4 91186923903359557163 91191832826739465773 5283418170096243366 91223358144588717627))) (.seq (.w4 91227861899540209161 47644276540023146142 91259387214208605771 91263890968366325325) (.seq (.w4 38069624007113458210 91294771150643699291 6335009468108283485 5283418994736275042) (.w4 91330798710714179179 79104172526803394157 91347205743484771954 91367074554254106235)))) (.seq (.seq (.w4 91371978186598686333 90887841261554631274 91403170420766711435 82508894395350928093) (.seq (.w4 82132843860826390954 91439532571465784987 91444036330933979901 41852312274349235626) (.w4 91475561643303935659 91480065397981224621 91491231939846606166 91511519252229299899))) (.seq (.w4 78878993915390460205 6562442938189482282 91547205620097785547 39031144692236197313) (.seq (.w4 45041198429323042514 91582957546347077339 44876817280853122781 37592244920532246242) (.w4 91619677930963771115 91624181690428819301 91635052939850942438 91655015137504042747))))) (.seq (.seq (.seq (.w4 91660210762319961261 5733781706273327682 91691055069965491979 2560996009309897329) (.seq (.w4 2707363031560396562 91727765147070144283 91732268901289205533 91742838958081312994) (.w4 91763794220987096875 8929086427095670573 79106427660033498930 91799823290448125755))) (.seq (.w4 91804327049180782397 8264805796375593878 91835219255036649291 91651204932206108493) (.seq (.w4 41042004159258074962 91871491456444309339 714521533500661597 91886988231026057058) (.w4 91907506509570023275 91912414265051750253 4463768535514874474 91943531801897770875)))) (.seq (.seq (.w4 91948443334391144317 2779422549758329474 91979566027757494155 2876250177220681613) (.seq (.w4 91509342683091869586 92015997721765388187 5182093465831645085 91455299762443427746) (.w4 92052026793981026219 1723329227351433133 92067786356830412722 92088055865676570555))) (.seq (.w4 92092559625081888701 92103122530245447470 92123422624450781131 92128588693933694925) (.seq (.w4 36925716298881470434 92160037598608400347 6335016065381998557 38195731668679958498) (.w4 92196143081300074475 5182094837624905709 91455301136843448306 92232172153532489723))))))))
def a11 : List (Nat × Nat) := [(9762,1035929630799093925),(9787,977382834569404562),(9788,950346393264021650),(9790,631413197772435147656128610460),(9906,1053946228331864229),(9907,7084198277838469963817),(9909,348491517758034379833402736233177141477421),(9910,619044377583675024133930393778),(9911,9445881516147971907759),(9938,42540468476320742558783275225283018908),(9939,604183656060523895077528502472),(9940,40878487241341823312368354152659861568),(9941,67405768868272040291057728),(9945,42540468354992645070808699440509190208),(9946,77380144799410671112683673),(9948,8523251547150365376687),(9960,113643749982281690901839897),(9962,8892393622247847714991),(9964,1153061707239088311),(9965,76473007712839731984875721),(9966,633900562830777709466725113920),(9968,1153058408301519029),(9969,6899911046515867852950),(9971,9003074083391569830021),(9972,2596457951153051749315560671019033),(9975,69953077689931415715115793814011543581),(9976,1022421581367271574),(9979,8449433044007592861829),(9980,21270183535853053596031773024975052829),(9981,2596448044913134018995616286638125),(9982,9298023808193998848045),(9983,918820095353978925),(9984,8855301943827497287725),(9985,8412471993069535789101),(9986,6641584561993418833965),(9987,1053937981793255469),(9988,7084346957107299483693),(9993,14500005568250816643076),(9994,14647579520840493056004),(9995,9298023808193998848045),(9996,2141044422608201274273327077520299428617232425),(9998,64079710024137339275747373),(9999,38092527430604781627492691643305185051671133396996),(10000,340323245631296214750212871232480861315117),(10004,123619748988161292562046997),(10005,119992971434735765549195285),(10006,21559758653639136243092067315356755583864928731181),(10007,1067448780675366957),(10009,75264709168099147875025049),(10011,742782159229612500528939638789),(10012,475399805867150473643086200836),(10013,15053407911356314222656),(10014,14463112100997608570944),(10015,14352431636555351261248),(10016,14610686055786576707648),(10017,14942727449113348636736),(10018,14352431638754642985024),(10019,119690740182520483524640813),(10020,475401014940562055260446801924),(10021,475401015383346975521706147904),(10022,3894532161857934192127529082945581),(10023,118481814416951248633200681),(10025,3894537114222111503578278169935919),(10028,1053937981793296429),(10043,9298023739466535247901),(10090,23386869803675523945654398351910265162872167669789),(10091,4645233881444833747499335682424994),(10096,42208100647473538823865207203677274141),(10146,191584598381559566790055272255920566849945831131652125),(10148,4320628671076925776881821068329024),(10153,1569464020174052496330782049140267074911588996652160327709),(10239,862822795544367872511637452811133424196652754250553994812783235244061)]
def s12 := carry4 8 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 8 (evenMask 3565) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

def p12 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92236675911748722685 92247928417790369194 92268126804298080267 92272704979547234317) (.seq (.w4 92283953778837556050 92303885399208665115 46182866667667496989 92319303696147980322) (.w4 92339589702860578859 40805568987522179117 92355376061317292082 92375594379345305659))) (.seq (.w4 92380792195190136893 38357862904545296962 92411905063659937867 92416821272206117117) (.seq (.w4 75692704090326736550 92448346589797458011 2876253755694948445 82493139802536190050) (.w4 92484296771797950571 92488879416004053757 92499445894546890154 92520404728707457147)))) (.seq (.seq (.w4 92524908487122394561 75854834501552081178 92555738020853227659 92560937559802005757) (.seq (.w4 92571535374426195630 92592462877450477723 92596966626392580253 38195734967239968702) (.w4 92628491944263852203 92632995703531806893 92644245185022034766 92664521016026505403))) (.seq (.w4 92669024774907011261 92679625064024280698 92700536349255704779 7487941698293334781) (.seq (.w4 78466802301231079634 92736579164973474011 92741082916677525725 92752328140111382890) (.w4 92772504058222256363 92777111988076323053 38114671548347335218 92808637308843237627))))) (.seq (.seq (.seq (.w4 92813141062473523453 4463775407514976874 92844250627912671499 92849170134993733885) (.seq (.w4 92859777845222612646 92880680334361010459 92885199206892740233 959975447180779530) (.w4 92916306571796586795 90939644442748684601 959975722060783922 92952741914132783419))) (.seq (.w4 92957257350690655097 92968515903083645746 92988777170784657739 92993286422589606141) (.seq (.w4 93003893033306857126 93024728727113867611 93029315489155031389 6724584069735030186) (.w4 93060815798251200875 78185451396864410365 90211950848216268870 93096845895886086523)))) (.seq (.seq (.w4 93101373635027575165 36916716521386819618 93132202891179368843 76059752917971542413) (.seq (.w4 1392322935568352154 93168823780391428507 93173431776773446785 62838770634561817174) (.w4 93204934485733974443 93209460851331604893 1392323485328346410 93240275749247295931))) (.seq (.w4 40400251892968195057 39186161228963528938 93276595986006974923 6335024591565260453) (.seq (.w4 887565597128165918 93312348734479835611 93317548069680335809 464582786730054894) (.w4 93348651930781655531 76014718572985885165 38429927920343359986 93384439178841989627)))))) (.seq (.seq (.seq (.seq (.w4 8352638044513501437 6435950310275850754 93421131324971983371 93425635280356138977) (.seq (.w4 6436356717263340202 93456515327142830619 93416628361002504925 7156583287825015330) (.w4 93493189674927825451 6884465390518575661 4229593449611790018 93528573058434638395))) (.seq (.w4 38184483077514633609 38943339652263592686 93564815845198307915 43777954089466612721) (.seq (.w4 4463401230008205334 93600574783060877915 78014318729558265449 38339750924450153094) (.w4 93636884091011506795 44858818549872106597 38312832612061561470 93672912890065232507)))) (.seq (.seq (.w4 79743701538358202193 38258424516113730090 93708941137253933707 90038930559627201169) (.seq (.w4 7886410862652426794 93745388023612875419 79815759679936306141 93760765089513606898) (.w4 93781037896835965611 93785925999336923821 82276977190982533826 93817451316927701691))) (.seq (.w4 327226812054372605 90122248016741928466 93853480393709363915 79257314156229729409) (.seq (.w4 93869242013363095814 93888821996171731675 89948859941098136285 93617041877341438614) (.w4 93925538532699054827 93930042286862017261 93940879387805000134 93960907902587413243))))) (.seq (.seq (.seq (.w4 93966071358516142845 44752952591429550666 93996901996323578635 75771529139097215757) (.seq (.w4 94013327239755506450 94033622867194848027 93731884729762095901 6211152546674642454) (.w4 94069229311242183467 94074158574444741805 38447542302820680346 94105017384087233339))) (.seq (.w4 94110187646389887805 94120736262936479898 94141712966398157643 93668835157751384797) (.seq (.w4 93617043801501508434 94177628035396838235 94182245795219917533 93572008080107807318) (.w4 94213106383959270251 94218274863876671413 1310602764688966086 94249085705700680571)))) (.seq (.seq (.w4 43156462561569055613 6454377438012901682 94285401545741345675 82229693203434216373) (.seq (.w4 38420927112054441810 94321431855531991963 94326362079600354153 38069646753438515902) (.w4 94357458453529797547 94362391151845853917 62758380804038872346 94393217664043623355))) (.seq (.w4 39994936722581136317 7589285643630284466 94429945541317796811 94434449297617232845) (.seq (.w4 38069648196553836970 94465544844592980955 94470478367188362205 1392333106128503482) (.w4 94501330921434293227 94506507442334243833 44437737519904080418 94537360065021780987))))))) (.seq (.seq (.seq (.seq (.seq (.w4 94200262937521988457 1167150994460394454 94573352853053809675 90192059546166119529) (.seq (.w4 1779640543784903698 94609415734937429019 93767917922786518029 94625852935558267370) (.w4 94645691232157344811 94236292564139656905 8183762649883739842 94681479926049317947))) (.seq (.w4 94686652796509135933 62622888261044814414 94717818510201496651 94722681870454400077) (.seq (.w4 75872865667741780394 94753784841488213083 94524523764990608077 1104103073590936390) (.w4 94789801062830351467 94200264861586072685 79295601934303364358 94825826556272354427)))) (.seq (.seq (.w4 94200265138258093181 4598898789616324102 94862292065568597131 94866798156125047313) (.seq (.w4 8832282714224594182 94897931502054712475 94902827228139920337 40798830189242912954) (.w4 94933641166840833195 94938856305133898181 338494366763864106 94969679515848189115))) (.seq (.w4 94848784582092563645 76656490422370960662 95005738824334222539 95010914448207283133) (.seq (.w4 42537223424985417390 95041734910862861531 77446876174275617729 38538027230760445154) (.w4 95077749137086260459 94524526238920606925 37781307044643341878 95114250107948803323))))) (.seq (.seq (.seq (.w4 95119001661313688829 38150718212566565434 95150091713115235595 90029934357260838157) (.seq (.w4 95166171297579174358 95186556049008796955 95191059808426656509 55336454940372403010) (.w4 95222141126558524715 43696901943952412193 38159722182012191078 95258178585214756155))) (.seq (.w4 95263117948896978237 75665687371811013154 95294642720120939851 95299147018730775557) (.seq (.w4 77016070375810663702 95330670211458311515 5470349128120947345 95346153585755710754) (.w4 95366025214023607659 95290140373482251629 95211327415510803826 95402611252164994427)))) (.seq (.seq (.w4 95407234239819982205 62622617300190004034 95438759554109842827 95443263311407523213) (.seq (.w4 95454155864179385458 95474370059038795163 79581585698938201501 94094435532562933154) (.w4 95510095322131113387 95515321454376560045 38159728435501368234 95546409167541675451))) (.seq (.w4 95551350524075615677 38123699913362391570 95582774684871730635 39490542637840338833) (.seq (.w4 95598393098054271114 95618237925726266843 5182120954359972989 95076221350849717730) (.w4 95654251948059829739 95659437743113282497 95670328646305710678 95690298954654852603)))))) (.seq (.seq (.seq (.seq (.w4 95695466815012209277 75890887488011371090 95726992127237989899 46218921582808835597) (.seq (.w4 95742364387554234002 95763021204562290203 95767524958810161489 62623283535537939730) (.w4 95798346176703669803 1435127438787782097 113320982515451014 95834348585445664315))) (.seq (.w4 95839583097437070909 95850148069322393574 95871108417273898571 95875612174507090805) (.seq (.w4 95886172949333295558 95907137487069423195 95911641244468815453 95922455733540372582) (.w4 95942466106431809131 95947670313094653549 37700364572069596966 95978754594355455611)))) (.seq (.seq (.w4 95983699386838066813 95994294181171184162 96014551738020439691 96019728462102942397) (.seq (.w4 38177746682330890770 96051098886054520475 96055757530608215709 96067014574566450410) (.w4 96086840985418639019 96091786602528679597 38123704036562453010 96123311918478436027))) (.seq (.w4 96127815672260765373 6445384532518374790 96159185277117703883 96163844746298828493) (.seq (.w4 1392346025488721130 96195370067321595611 96199873821597761917 38087676064183520890) (.w4 96230672362063963883 8929120511813002989 95067218824555046642 96267378455421298427))))) (.seq (.seq (.seq (.w4 77473907120751268417 96282940241454432962 96302785069126428427 2588052786224867085) (.seq (.w4 96318524767058437906 96339486353759840027 96343990109120276253 96355234230496529110) (.w4 96374790505085708075 96380019180263745325 96390610948402840482 96411534328262207291))) (.seq (.w4 96416048252991612673 96427305980750857834 96447573565348947787 96452077319668148045) (.seq (.w4 38159735582381441450 96483602642490795867 95416249685422417757 38087678263223560034) (.w4 96519186687110326123 7487970835508275053 95391480196765755250 96555644429993682811)))) (.seq (.seq (.w4 96560164537244100477 8831569818471514670 96591689853042337675 96596193607274506125) (.seq (.w4 2004838873371119354 96627718924665530267 96632222684385379513 42122904628867531898) (.w4 96663054278919890859 96668251756284350237 96679257008686138486 96699101836358100923))) (.seq (.w4 47416886501065926565 95238359183835178946 96735788416210479051 96740309896668686285) (.seq (.w4 96750894520566942266 96771835212622112731 76681277434642606045 5814885532526595730) (.w4 96807864289627645931 96812368043880220925 1347314977055050454 96843442699203946491))))))))
def a12 : List (Nat × Nat) := [(10331,2854756753676519707011796308873172557999972381),(10334,3894475212686638517525924435984408),(10345,119690740200539280080633901),(10347,13466987923216584507456),(10350,557131053017669161123577012288),(10351,2596448044911289128411064634253350),(10352,90678180498028845903151116),(10353,9003074083391570387145),(10355,1139539913710534820),(10356,604186074244249558057103949973),(10357,633900564048285335228301426752),(10358,77380144857964064949002385),(10369,8265006123016048091165),(10380,5192913425519256771686855714480192),(10381,742796667409426589647404040221),(10382,742794551789242264046348304413),(10383,31903622086826264738720442891196997696),(10384,604183654732200671040511303725),(10386,74357940935341590908985525),(10390,1035945575462731840),(10391,9150449822614476824640),(10392,8265006107076955349056),(10394,9224480048271284674723),(10395,8449599696438547857609),(10396,9187586560123261616281),(10397,8560320698775009566884),(10398,9445872513899338408141),(10399,71335072938943510937370772),(10400,113643749982281692176883753),(10401,316949224048065842718584512553),(10402,1042378157912797450335636717588),(10403,304565894498710806495758680084),(10405,261357961744165194613443246766515097542697),(10407,12857024773745055529661121811807116547339468115288222289174557),(10408,8539194053946447652902923770560541),(10410,4787223139859143336203541802188845),(10416,345764107070087620497005654138677235023903),(10420,212531569282721912168358595462000495398960072679849988),(10424,279803767285179153223067574289),(10430,40546241087151246078516847337702195245),(10433,314473343563581122711832993812),(10440,42540346752143190420129134273398775872),(10441,2576168113607633973536855962279977),(10442,31904048027331764154022741827763306527),(10443,9445854487955688054937),(10445,115457138711704184553979935),(10451,314470925859569880993290854431),(10455,4787215708289640379193923034316864),(10458,1035945575462731840),(10459,8265006104876052643869),(10461,9445818462457673941163),(10466,8449473576404306247744),(10467,113643491687322916472946713),(10469,77379554490087314501656721),(10471,1121532110324629568),(10473,1112499072009691200),(10475,9113723013838665064601),(10480,9335137999113988603968),(10490,5010282592594037414749497065676864),(10491,71031476294350916843241536),(10493,41044559598795914203203642290483724333),(10494,1053962173263904832),(10498,69521536640073128023162944),(10501,3894475209663696680078664464932868),(10503,9187564044325020500032),(10504,9335119980317432610880),(10506,2631806476274308623424324623456635203107684397),(10507,9445881521098727080111),(10509,703175634828831635082737590292),(10513,2596462902611567763254814907473965),(10519,567622891524505341462682045016715659837469),(10520,633900564749369706868299464768),(10521,76473192180283218194858048),(10522,70730610038143395672096832),(10524,76473192171276018604572736),(10525,75264118786713800052047936),(10528,111225898279994890138460208),(10530,9187514495932959293504),(10531,40878101801275395713347914933757829184),(10534,8301940157859738321041),(10535,567034573221262736628322025536),(10537,2141086618785057962796541173425400218470572057),(10538,4949492321115697411264014915731520),(10542,4949504701725016084679743545573440),(10544,9187528013328978280512),(10545,75264229485192640751730752),(10546,626469599414260172175665610816),(10547,9187514495931549687872),(10550,8458081755155904919684088640938025),(10554,5192923329040788656936458657194048),(10555,77380587593328784166871185),(10557,72846599215900015323512896),(10572,4219236426774196490002951008534665),(10577,981900727847977115),(10581,75264229485190441594257472),(10582,9298023803238411116589),(10583,42540346794248869488794698355050020928),(10584,8265145763750145671232),(10590,2854834338554678754124141380354230424843919389),(10591,9372063014106321395776),(10593,2854822088389469600339456698868362881188306973),(10611,9372063005310228373568),(10718,191585054955866388906768160480799419106233031164502045),(10721,633901773564549396599963910208),(10744,9387332215066898888973316606073388674216064707290769673516103949707616276),(10751,25703166633944281950597777930555095038341623285116003959038615776776711503778145036349670995572006932)]
def s13 := carry4 8 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 8 (evenMask 3565) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

def p13 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 96776339521741293565 5904958074834036738 96879504756451747851 96884426184476370957) (.seq (.w4 39384717979586284234 96915951500197013531 41346035857825203997 113329503795587106) (.w4 96951841626447325227 96956484328521771053 96967045312460785126 96988009644003338299))) (.seq (.w4 96992513398121211965 38357898089185804714 97024035353772861515 6335053179286982269) (.seq (.w4 97039118299665705042 97060067792840730715 97064571543740524637 95391484319965776442) (.w4 97096092741656553579 97100600619072005509 94499339554398307138 97131412284958222459)))) (.seq (.seq (.w4 97136629690970971225 8490026459984694762 97168155008451127435 7722162964037108581) (.seq (.w4 77250985845557471378 97203733693071534235 97208687831331678365 39114504475864089106) (.w4 97239769705637652651 94524542728353392813 5094313165587351254 97276225662747846843))) (.seq (.w4 97280745973034035389 97291331836002045914 97312271290973464779 97316775050354131789) (.seq (.w4 75665719876243073142 97347851079010396379 94317377970096088057 94985432064504792318) (.w4 97384329434778740971 43129464880264161517 14234094224163746 97420358030692886779))))) (.seq (.seq (.seq (.w4 94857810478400055549 6292247370575815590 97455996707275974923 97460891338061662661) (.seq (.w4 94517765101558055550 97491725612485880091 97496920404542114525 39654214807940106338) (.w4 97527748224923904299 75717512886876900541 97543785340751227186 97563760254392641851))) (.seq (.w4 97568978548290267453 97580182061850729626 97599804238418061643 5001992082077559117) (.seq (.w4 94085444551228434770 97636532939984120155 97641036694106188125 7877540758982378050) (.w4 97672110528246491499 94200286851722684781 75926931403430563834 97708591083740113275)))) (.seq (.seq (.w4 97713094835780757885 6327571999133418402 97743879294327892363 93632833850392731877) (.seq (.w4 7544248067003646214 97779926507979975067 38184515516285364449 94337647504761203106) (.w4 97815973447131638187 97821182053532871085 97831696789828174734 97852707371605469627))) (.seq (.w4 97857211125531978173 97868442743308423074 97888286815066171851 79437488924419467725) (.seq (.w4 5571699673928699442 97924308327822698971 94200288777797937629 82628261054535061994) (.w4 97960399315970206187 43156490879291925497 93499253808234893218 97996113853288196603)))))) (.seq (.seq (.seq (.seq (.w4 98001327416296607277 1842273261787693658 98032397330225998347 651518140486010809) (.seq (.w4 3004612770683331890 98068739899910695451 1525216745820562533 55336476793333787170) (.w4 98104904555768228395 98109414628812147893 3653167881948889654 98140245745732332091))) (.seq (.w4 93821988061648783149 38231806095779564374 98176969016566524491 1723375956789078605) (.seq (.w4 93400901805948185170 98212848900442335835 98217501842603813469 7039727054862828114) (.w4 98248571280583469675 94038161665130014045 43527343472871621514 98285017960742562427)))) (.seq (.seq (.w4 98289559991467944421 47220985454461338282 98321085306179857035 40373269055178844813) (.seq (.w4 98336822464701416406 98357114377965578907 90183081208742980253 77710362078589390562) (.w4 98392986566622620331 98397647206213266093 77791427146762047418 98428726329524529851))) (.seq (.w4 98433676275911797437 37141668835439282730 98464463958904056523 43723948275276749825) (.seq (.w4 1563082795388895926 98500491175411755739 2876299930231375101 5309765905097297462) (.w4 98536548007595911915 2876300204752766205 337791916482366166 98572606560148302587))))) (.seq (.seq (.seq (.w4 2876300485278827773 6750917785860049978 98608572410126576395 2876300756919780605) (.seq (.w4 1563231710503391790 98645172884472507163 2876301029415871841 1563294863704623526) (.w4 98680635162585901867 2876301307423753469 1563338088257586378 98716663957771955003))) (.seq (.w4 81914475043929457917 89256862959295922870 98753364347609328459 2876301859155084541) (.seq (.w4 55335750565943483210 98789131804458265435 2876302134331311357 1563476901606892406) (.w4 98825475199241726827 2876302409248015613 94958420087553304782 98861509287660399483)))) (.seq (.seq (.w4 2876302684252800253 95075513677867033630 98897544131993316235 2876302959183135997) (.seq (.w4 94616156136604084782 98933117118313573275 81175886349906773761 98948951305526094754) (.w4 98968913093747452843 94200296749275065261 98562033026274863854 99005636776784735163))) (.seq (.w4 99010141428607921085 38303870286937591594 99040925607805496267 98902055313540424697) (.seq (.w4 38321884960327115890 99076984366212754395 99082199572303581053 78295835527747644146) (.w4 99113011308120943595 99118228645414178045 99129418272172059442 99149753962797902843))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99154257716149791741 38565080164845136614 99185783031864142859 570462149052991869) (.seq (.w4 82132903234907319314 99221632474152086555 5470378818153524253 3049623821856186734) (.w4 99257841178762718251 99262344929761035469 94977169921927941510 99293870250641763387))) (.seq (.w4 99298374004909017341 41366320232589577278 99329460892299603019 4101285356431478557) (.seq (.w4 3067709276310907986 99365928393290460251 99370432148706951421 75665735544403280486) (.w4 99401957466350201963 99406461220605919869 78304845200922396442 99437297625503804539)))) (.seq (.seq (.w4 3849084596176858237 38456995972828277890 99473860716456488075 99478519364403873305) (.seq (.w4 38511039443236687210 99510044682040290459 93740933714013891629 38456996522588245354) (.w4 99546073616516033707 85706512248128973997 99561134091139940778 99581363816601136315))) (.seq (.w4 99586606580100803761 99516800820237468482 99617418314706496715 99622635651999771681) (.seq (.w4 99633891661772095538 99653998098725383387 98857023990130322325 99669232508111569882) (.w4 99690190041230519531 46966549354973539565 7940530886903990598 99726219113445633275))))) (.seq (.seq (.seq (.w4 47786204762041264697 99741905416348371362 99762206400706161931 99766751939595643453) (.seq (.w4 39114477056941756322 99798277257151819035 44003181625149246589 99813330378887701058) (.w4 99833833401707834667 97406866278803352877 99849885429661609266 99870335400459545915))) (.seq (.w4 99874839151716379965 2977641406963532698 99906312314861825355 98487730739385511245) (.seq (.w4 38006246301965894082 99942393541475085659 1723389426041358589 99957400280836779362) (.w4 99978350117694647659 99982926365586664813 5958870085063846726 100013980954499132795)))) (.seq (.seq (.w4 97406867653362715853 100030214338878811522 100050009757246991755 100054984511200734605) (.seq (.w4 100066242379985585450 100086038554268052891 78608843363851190845 38015648157186001086) (.w4 100122076216101612971 82526975314821403517 6076119874754489778 100158095598554361275))) (.seq (.w4 80104038984755490237 100173606048311938098 100193892810938822091 99802784029667536333) (.seq (.w4 100209639793135363202 100230626119054437851 44030206524698431281 44320688735024754146) (.w4 100265924910055075307 100271158942624951789 100281656155491419118 100301948827993288187)))))) (.seq (.seq (.seq (.seq (.w4 100307188017960627709 100318445883278402778 100338713335610125835 79419493221215783753) (.seq (.w4 7030884645037059602 100374729763247533595 100379246161878059261 100390503752198391746) (.w4 100410048069598621227 100415275228391058989 100426479841380795942 100446641740718452283))) (.seq (.w4 100082009136132042301 42960603296838889026 100482829623218056779 1723393543882714701) (.seq (.w4 6724640969895882322 100518104084467854939 100523362443875626589 38502040215502061842) (.w4 100554187378086555243 100082009960871669337 89608871744474361458 100590187587937414779)))) (.seq (.seq (.w4 100595420590166549497 97363376648410276426 100626902892531592843 8352693299145649805) (.seq (.w4 94976990632892866926 100662504116583575195 1435164541902433949 100678037793909154982) (.w4 100699004048894504619 100703507803193781933 82277029967943320258 100735033120858484411))) (.seq (.w4 100640457689057242813 960035371021676226 100771062193023790795 100775565947292659405) (.seq (.w4 97391110867158740642 100806344976901517019 90894668641565191901 100822428203497702398) (.w4 100842396863666761451 100847624096564676053 85699766784264913638 100879149414213660411))))) (.seq (.seq (.seq (.w4 100883653168463654553 4436815382871687794 100914705696115830539 99028170391166430989) (.seq (.w4 98201029411567714986 100951151067257286427 100955711306643844893 1482454577076650610) (.w4 100987236629894311723 100991740378455781165 100921934143260897042 101023262471997271867))) (.seq (.w4 100640459882311757629 62857510848641806146 101058575143351267147 101063798522192899917) (.seq (.w4 100930942373311983414 101095323844953157467 79167297414499142397 100921935448937246562) (.w4 101131081613015428971 101090820669987663725 100588669351391833970 101167363022832971643)))) (.seq (.seq (.w4 101171885743655399261 39186576020186465578 101202930024970366859 101207914814226870157) (.seq (.w4 98553042869580350070 101239020805591576475 101243943883897089949 101254474082112390338) (.w4 101275448792286146475 94200314339496078221 94337674168121577650 101311468521297981371))) (.seq (.w4 45570445838013211197 101327176058687888466 101347527348254846923 40760601716359202393) (.seq (.w4 101362827998098506182 101383509897716608987 101388060175049183729 38970421173868708106) (.w4 101419572642159177707 101424089241394393069 38312895903152620214 101454853977234124795))))))))
def a13 : List (Nat × Nat) := [(10806,2854782615634906771477694947413900796075778077),(10807,9445881521098324631742),(10813,9076653869361651720339),(10816,5192928283521028834043678942421056),(10818,69521684200514367987908672),(10821,584377824689827825833135603776),(10822,336237032233336126432450436024687005270061),(10823,8486515703133859479616),(10825,7859177755599434850368),(10844,34895492637060042005488945351777591297752783101972),(10849,332152148205368505155506991531263968567360),(10851,930967483902603374943049023529),(10852,8670811988390866837658),(10853,8449599694789079015577),(10854,70428378565218192707625024),(10855,70730462477704354730606656),(10868,4645216557235902380881931960361024),(10872,294662374184427762097542504477),(10875,4949477464928384057049301357068352),(10876,40878710357753704542293056281757786176),(10878,5192913410709730995948113196089408),(10881,63140926257730426032597428206836154388),(10883,70126220964851971756728453),(10884,93089501971846010809688084),(10889,5192923326925168486130452912144448),(10895,7859177766045399294016),(10905,2596462903820161541497008299548708),(10908,5192913427031816187929020820095040),(10911,4949492320208892289516409109790868),(10920,5050887034950500806108384641359936),(10929,573067409963207256272621132014228926177309),(10930,619043772456565308534451011735),(10931,66195773015887452946071616),(10932,7084346957107299229741),(10933,76775608125129664848863296),(10934,72241951834134068348198976),(10935,67707557556286332408307776),(10936,633896635297698068358312624192),(10937,9408915967108314955840),(10938,9408915964909291700288),(10941,9335119980315687125056),(10942,8597214173177123307584),(10943,8301976196005223071808),(10945,8301976191054266630208),(10946,8818593111511338451008),(10947,7084346957655511531584),(10948,626467786025566772429973225536),(10949,3300858778075579304242670727476909462767583268),(10950,41875712429751166315396940427753234461),(10951,71032841375939167525929024),(10952,9371954901322757447744),(10953,5192923327226772643631619696885824),(10954,5192928265990202425019409860796480),(10955,41875712380209685986959947801137750041),(10957,5192923329947482985618633518874688),(10958,8412580050869464596521),(10959,1117018059497611305),(10960,584376917884760125823790219328),(10961,7084058666250021478441),(10962,348491517514553856119907403288956002369581),(10963,5192853998050842584355536437641280),(10964,633902376219507131410084134976),(10965,2854842510482304187542624906751379226986676288),(10966,23386847580515203574078369161263397011183840337949),(10967,23386847580515203574078369161263397011183840337949),(10968,9335119974268373172288),(10969,633896333066243164700683403328),(10970,9372062987713814339648),(10971,633901772974199541944942460992),(10972,5192923324204642562041830095847488),(10973,42540083088255958076655939947095523392),(10974,4949492320208597141615628541362240),(10975,8744788135112648556608),(10976,2631803753516588216652835353144983278263468077),(10978,5192923324204863922955320508153920),(10980,5192923331761572758883666641158208),(10981,574473397275329173495563026496),(10983,633901773896608808174005780544),(10988,3791471088057787030487711502091350845845577757),(10990,8597214180323948888128),(10996,42540427933790804557315370684647342144),(10998,42540427933787781836906436543929778240),(10999,38690090826178260422271017),(11063,37222278421570768761363444362690076701),(11064,567042432309050922642283823168),(11068,4645206653715735694309218853978176),(11069,9335151500017132019860),(11071,2854842505331484856647264612146870419477307421),(11072,130568674473315361714708522),(11074,2596462902610534560936903225671705),(11077,4949492321115697388739418702127168),(11079,5071211536631329819296154120265792),(11093,72241804246670679789674560),(11095,7626948620727318596226433080008729),(11102,911162559226249510770316804141),(11112,340323744132384216635779547560229087887424),(11162,15237582612070249259037),(11166,41376866516031148627901874844036440128),(11169,334878395149306299592206364940423528857664),(11172,633900564749428249264871645248),(11233,2854834338554678754124142302813031300260503581),(11238,633901773121836552625983455296),(11242,47356100337158310977171524996653359124),(11243,5192853998051395986673898896621632),(11244,5192868854842139165474352169558080),(11246,337598327347407119223162016611972878221376),(11247,40877817827733299387805623515331199040),(11248,261356964518904975076238411173628077449280),(11251,212531569238123145692193671733344740201491626771849234),(11252,5192923331760871773598917644386368),(11253,77380661434353770145702059),(11262,191585238111945239652127829165710864078502254839406621),(11263,39714905610501136157781692953180438673)]
def s14 := carry4 8 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 8 (evenMask 3565) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

def p14 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101460118313245126653 37241039466718445866 101491643631122165771 43796028964875316125) (.seq (.w4 45626742247762341906 101527672707991384091 98487743110831714333 101542725349001805990) (.w4 101563701776947523627 101568205531323871277 101182414563948014846 101599243831610617915))) (.seq (.w4 49128291748297874425 94977187789128205178 101635759920855560267 101640263674621636685) (.seq (.w4 101651328235652124258 101671788033921429595 101676292750240909565 41636554352312077374) (.w4 101707361495689637995 4101303498511748893 101722824529008308338 101743847138483941499)))) (.seq (.seq (.w4 570481665076670589 93400929019068592258 101779876205850964107 101784379960309624973) (.seq (.w4 6436420489424299298 101815129303258673307 101820409032152494237 101830920540798193622) (.w4 101851934354071269547 101856438109735765529 101867695150300283494 101887963427371135163))) (.seq (.w4 101892467177972609213 38565101055725448446 101923260774298595531 101928496252005429453) (.seq (.w4 101939731028987757238 101959567541603053787 75735561095358491249 101975781335205037022) (.w4 101996050637678358763 102000554397331639013 82087888679273890614 102032079711393984763))))) (.seq (.seq (.seq (.w4 102036583469230633185 94067463962959447446 102067623558657519883 55703550774010491149) (.seq (.w4 102083162183400557354 102104137853301862683 8460790957747777821 95337479607637946658) (.w4 102140166926958768427 102144670681262764333 99723985919576785062 102175709949720703291))) (.seq (.w4 40409327264094007613 47239036137081055962 102212172704512651595 102216728825014563149) (.seq (.w4 102074865474824219902 102248254146174169435 102252757900607664477 6004078498636776166) (.w4 102283800257794060651 102288786972523409737 102074866024584229186 102319823832134889851)))) (.seq (.seq (.w4 102324816044422376265 38565104354285470618 102355606338551329163 102360845112602046861) (.seq (.w4 101183058809088553182 102391881357457535387 45894713263230042685 38970428870508827214) (.w4 102428378958748889515 102432903256402080173 38078716419169469110 102463935103208960443))) (.seq (.w4 40787631835551931313 47536275911527543234 102500456756317172171 102504961403917218209) (.seq (.w4 38565105728685491098 102535997919931314651 102540990469872855557 5877979908110459530) (.w4 102571756786847756779 5182174002919289325 98706175702351131122 102608544859713876475)))))) (.seq (.seq (.seq (.seq (.w4 45894714912272568221 102605523458955561702 102643798231812846091 102649077689942848013) (.seq (.w4 102372106348790722438 102680111733626024475 102622056364881261085 38970431069548884514) (.w4 102716142729670341163 102531984650961465857 98453260883777729074 102752503579202990651))) (.seq (.w4 77482963792800559677 38970431619308892738 102788666928959500875 102793193975370789453) (.seq (.w4 38457021536668617322 102824226028357071451 102730143855437722205 6436394994559267426) (.w4 102860748363203261035 102865252122906856905 38087726916984259122 102896665286944141947)))) (.seq (.seq (.w4 102901281192869671549 102912346233152340778 102932806512455889547 102730144683840549517) (.seq (.w4 101957777382112670354 102968347401194222235 102973339338415059613 6004083996236858086) (.w4 103004372281205109419 40787635953193996189 101363202794221122226 103040893727394149051))) (.seq (.w4 94524586981797417073 1698643302230700738 103076922800052286155 103081426554300701689) (.seq (.w4 6004084820876870618 103112446989957247707 7488021138413193597 38222801095837528802) (.w4 103148921432005849835 94524587808787826673 103164534480721326834 103184801795736253179))))) (.seq (.seq (.seq (.w4 103144477767924232957 103200671442198770434 103220299803519005451 89750772756804029149) (.seq (.w4 103236592074763420034 103257067128756548379 9100310904733189825 38970435467628950306) (.w4 103292602657373598507 103225543385993753389 5283510529777644338 103328381521657770811))) (.seq (.w4 103333630057593466305 103344170079137732846 103364656127488996171 45894720684990154433) (.seq (.w4 88167758621664260946 103401156478317540187 103405688201369400157 99723995540376951026) (.w4 103437213519039345515 103441717273290360513 38970436842028964082 103473214072359662459)))) (.seq (.seq (.w4 103477746341411337085 38457026759388695146 103508773171757233035 103036393852779148173) (.seq (.w4 103524555819362172962 103545296817730270107 103549804488987250633 38970437666668953710) (.w4 103580833033542087595 103585833555206648749 103597091975840284790 103617320945329550267))) (.seq (.w4 103621862632785213641 5283513003697635626 103652648528867668939 103603848509118002125) (.seq (.w4 103020632391772189650 103689417016831292379 103693920776583136961 37159991715986030702) (.w4 103724953306867610603 103729949848482132881 6004089768716944282 103760977018647393275))))))) (.seq (.seq (.seq (.seq (.seq (.w4 37653136386740755377 82087829099590366210 103796742826230985739 103802007992280042089) (.seq (.w4 103812804268753047058 103833485137578996763 40787642277113934877 45626760114962609186) (.w4 103869068426232378411 63269611895705585045 38159792207662330930 103905082173688034363))) (.seq (.w4 103910095207976951777 38457030057948787710 103940873407478019147 103946124276042871885) (.seq (.w4 99723999663576990438 103977153717783934043 103982153346160303281 103992683546433962438) (.w4 104013568374666867819 104018182423673834001 104029366484154057026 104049540271961191547)))) (.seq (.seq (.w4 94200335510886200413 95337494451158159198 104084947295156745355 104090240561615516813) (.seq (.w4 104101499257303772414 104121715513747485851 104126269639370754781 104137045368720212106) (.w4 104157348486582547627 40112104807020672173 45005265840305517746 104193824026540553403))) (.seq (.w4 104198327779325162685 104209213463680925806 104229849596127524043 104234356851239335117) (.seq (.w4 38087737362424400490 104265381001575970011 104270385926702413021 104281641112105272218) (.w4 104301398940919706859 55271222252604273901 103759227678501025010 104337434953485825275))))) (.seq (.seq (.seq (.w4 104342444066912646397 38565119747565699994 104373218971730752779 93236567660712211725) (.seq (.w4 90329008911216937610 104409767906471228699 104414502214219642141 104425314708832037714) (.w4 104446027528470705451 55271223351764628781 38457034181148849458 104481305362793936187))) (.seq (.w4 89750782377266033981 98678439559578957122 104517329005588428107 104522589426468304205) (.seq (.w4 104533063824703375418 104554114742325785947 89750782921781065053 104569415190948233606) (.w4 104590143816097510763 104594647570121536877 104605438284252729974 104626172887842862459)))) (.seq (.seq (.w4 104630676639960053117 38565121946605732762 104661696944173921675 104666705717839050125) (.seq (.w4 98526047660296547146 104698231032085394843 104495569206605821341 104713197845484582306) (.w4 104734246981986334123 104738763861653239109 98751215821919225778 104769503921844696507))) (.seq (.w4 89957950159503263001 104785563715099342274 104806084673702901195 101298014290467665357) (.seq (.w4 104821350757001246162 104842301074895451611 104846851077350136753 104857378248352203178) (.w4 104877873643310462443 104882880148949218797 6004098564877075174 104914182403479746043)))))) (.seq (.seq (.seq (.seq (.w4 104918909217279882749 104380729100038222510 104949634644090992139 104954938292673230349) (.seq (.w4 104965746664147954406 104985703023530653211 104747772979398882845 105002222550084662818) (.w4 105022444991281280555 105026996436844977145 105038253271251028266 105058521754465121851))) (.seq (.w4 105063025502806903341 76116138938180962878 105094330099436795467 98631885515367691853) (.seq (.w4 103002628988462827818 105130579898258863707 642565098291639869 105145566636920440418) (.w4 105165807563656312427 5470424172007260925 105181626426425521778 105202638042085111419)))) (.seq (.seq (.w4 105207141796211897981 101444329916207117922 105237894432195524235 105243170868238747901) (.seq (.w4 8003699548229602274 105274696179955447451 9100326297119012509 9129599729952274082) (.w4 105309991677375723179 40760631947335874221 77467220750552184498 105346754329633797819))) (.seq (.w4 105351258083935695589 8120793963181246890 105382783395890378443 105387287149707310797) (.seq (.w4 105397783815389069922 105418305598626379483 105423316221947066077 38457041602908947266) (.w4 105454037802385848043 105054021332778137325 105469867797710288626 105490870611167327995))))) (.seq (.seq (.seq (.w4 104495575254110615293 6724679178216453890 105526899689166386955 105531403443371246205) (.seq (.w4 5571713005951782186 105562124193449031451 104495575804015284093 75665782823764014882) (.w4 105598926221378500395 105603461585000773421 38457042977308967842 105634226867467892539))) (.seq (.w4 105639490657410896409 6967874657614433842 105670233330659014475 105675519731026364669) (.seq (.w4 105686778008541509438 105706304527597221723 105711548796778100573 105722012202253027746) (.w4 105742325353158981483 105540412291965259645 105758835121547294578 105779103192435046267)))) (.seq (.seq (.w4 105783606946723312965 75665784473044038318 105815132258652829579 5470429121389311885) (.seq (.w4 671843752950544274 105851161336256051099 99919920781646935365 105866466589674457830) (.w4 105887190404233344939 105891694161245288365 38970455533869220486 105922705664544782267))) (.seq (.w4 105927723230392268733 105938981649273238802 105959248546122872779 97424927411328558073) (.seq (.w4 97490229641681483730 105995056553313613787 105999781374113628557 106010301058696217066) (.w4 106031306695100250091 46273043391324141549 106046613186119876702 106066570093513586683))))))))
def a14 : List (Nat × Nat) := [(11279,73752555643291296035201172),(11435,2854842514802295178796571130002618832558301213),(11449,41210611604506991504410990953475014685),(11450,69954517817774322574341550990921375773),(11588,2854842508488462198818220733709535296226664477),(11589,316949224232335098682789928998),(11608,21270102314588638450665121381947195412),(11668,2765602763406612686424463342093584709817016356),(11675,1427412408647465073324393804880092133893414924),(11752,2854842508654615698291335217822511178761707549),(11753,41543324368025865102999615325200064576),(11762,23386869803675523945654398351799391043645933428765),(11763,23386869803675523945654390794426377778895759155229),(11767,191585238078509096771630870568439430740131432776458304),(11772,1508150732811817453583257710328959476058960058394954940480),(11774,4949460131047529575129107089522839),(11775,567041827846181656520033493141)]
def s15 := carry4 8 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 8 (evenMask 3565) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

def p15 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 94200350904166404725 106082870269242685442 106103364835766089739 106107868587764791309) (.seq (.w4 106119127008768049542 106139393905413765147 106143897665712949177 6004108185677245694) (.w4 106175422983347288107 106179926733945092141 106190666938991919554 106210935216079550523))) (.seq (.w4 106215955805573527613 38970458007789286674 106247479751022917707 106251984877400668237) (.seq (.w4 37772500781788692742 106283510198359472219 106288013953308838905 106299272505701843290) (.w4 106319489037023492203 105855668660011317357 43176820884393343090 106355553362014025851)))) (.seq (.seq (.w4 106360072093184604285 63325695407003943654 106391597413374802059 106396101165005977741) (.seq (.w4 37736473084289761646 106427537838532901019 106369079846121524985 105993029311597033634) (.w4 106463132603338897579 106468159312803706789 106479358766446693094 106499684629481699515))) (.seq (.w4 106504188384702645757 6004110934477286654 106535713702315997387 106540217456601612861) (.seq (.w4 38565136515245949622 106571726144140392667 89957963899568699613 106587003566152385818) (.w4 106607246760630991083 106612275596376717549 38457050673949065958 106643783738182514939))))) (.seq (.seq (.seq (.w4 7488048075880794365 93688435779415488770 106679829984278395147 106684333744105765133) (.seq (.w4 95319500118888983358 106715045835561941275 106720362814289262877 105947995514363359918) (.w4 106751888133702990123 106756391881850796333 38330950983902710406 106787394937624377659))) (.seq (.w4 105855672237401356513 95328368719739202 106823946277546015051 89750800244793977817) (.seq (.w4 38321944334408005970 106859454387092371803 106864479103692355489 98517057228722056018) (.w4 106896004417794521451 101595267814544685421 7373208244877937494 106932033489781569915)))) (.seq (.seq (.w4 7947417437886746569 106947291536363010434 106967530470234044811 43219609990873266573) (.seq (.w4 106983300473455294866 107003612318691146139 107008595387292105117 99724023028377338778) (.w4 107039598372197677483 107044624457306257837 104380745317958435510 107076149780769061307))) (.seq (.w4 107080653534601198013 107091445688390560490 107112176722434505163 107116682606985124857) (.seq (.w4 90329008911376365938 107147956480071875035 40112127625846874081 7589382951151778274) (.w4 107183716652658375147 107188740744893741549 98760254082520072886 107220199754140137979)))))) (.seq (.seq (.seq (.seq (.w4 107224769822682009501 107236028031477659982 107256295139315989003 107260798894560549881) (.seq (.w4 107271922962957994282 107291551530436704795 107296827966479972821 81870944177744689678) (.w4 107328287244177553963 7722240476182260205 37358177862470746338 107364382355515685435))) (.seq (.w4 90021020345643567869 3572173732817276882 107399955195763014219 107404915182176847557) (.seq (.w4 93201997953997095170 107435914658393012827 98361687401284024925 6436411212624169770) (.w4 107472403944127511147 94920937560887048813 89266201249499227170 107507976925359553147)))) (.seq (.seq (.w4 94614693061069683325 38321949557128084098 107544449918944066187 107549031463896005261) (.seq (.w4 38321949832008043846 107580556786612222619 107585060541671703813 107595566821952848762) (.w4 107616585853238426283 1903591956921236141 76233252044972931762 107651838744733072059))) (.seq (.w4 107657118685469607709 62839547028053076450 107688644000545422027 107693147751506033357) (.seq (.w4 3076780247726558770 107723915648948157147 107729176823321639645 93598917940791362126) (.w4 107760702141083859691 1903593059818709593 2320176060088367858 107795966164884175611))))) (.seq (.seq (.seq (.w4 98082466971042233085 98661179563678022402 107832689853253991179 7488057142132652813) (.seq (.w4 97985639894452452114 107868721742130887451 106657321211489176765 8183863599564745886) (.w4 107903997030610156331 5470445063093140269 93058702451869137714 107940776725353511739))) (.seq (.w4 107945351254584900413 7039949843972639538 107976876572079209291 107981380332560321277) (.seq (.w4 38537333577115151614 108012446258841172827 108017409398663330653 108027892594996317818) (.w4 108048871294034426731 79311465648514972525 39114587214745348502 108084767118868003707)))) (.seq (.seq (.w4 98929145906185673821 108099933421486128002 108120775435915279243 108125496620156237421) (.seq (.w4 37042931935914887142 108156479328820050843 107485985747386022813 108172589424731667362) (.w4 108192561864471919531 43156568939638864813 97508261082751220658 108229073553256004539))) (.seq (.w4 108233583829920824253 6499520087728210938 108264324033483553739 108269612907752084149) (.seq (.w4 82132972504668310318 108300354548491533275 108305641979089566685 43347972788633644286) (.w4 108336633140810529771 108341671045359778797 108352145171116081742 108373079614811192315))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108107484144064052221 6562571582031444994 108409225434875214859 8929213426713279501) (.seq (.w4 103128755066989624338 108445254507124407323 40877749455512452125 1563079428715494434) (.w4 108480520798650154027 108485787339145919529 108496969956517101978 108517312650896129083))) (.seq (.w4 108521816407009442877 108532611175689358150 108553341722898906187 108557845482628234317) (.seq (.w4 62614373918684612266 108589169040212278363 108593874550765435997 38970476149869513130) (.w4 108625323868753673323 107999399678391925869 76449432523726830706 108660657499548073083)))) (.seq (.seq (.w4 5470450832978525309 93058708224349224066 108696655853840940171 108701961770539682045) (.seq (.w4 108713218879823723350 108733284228296522907 108737990838352919709 108748461938347739562) (.w4 108769396382042864811 108774019908087626925 3545162855373253410 108805476031476710587))) (.seq (.w4 5182221556338441405 107992645688229805250 108841464898859482315 108846078054068698317) (.seq (.w4 113420282918470250 108877603369769417947 44039279694233517277 2545364562737006318) (.w4 108912858460220210411 108918136195883252973 107389164162802162726 108949661515920358651))))) (.seq (.seq (.seq (.w4 108954165269756689661 39411831662151877114 108985182754551545099 108990194339918691597) (.seq (.w4 109000925132543100466 109021719657113632027 108053445898118366525 38357989899107220770) (.w4 109056943068137307435 109062252489529395609 109072736504700077394 109093777800915762491))) (.seq (.w4 109098281557548645693 1482516699957577254 109129600995528195403 109134310633327299325) (.seq (.w4 4995324684186594558 109165045676997000539 107873303006257921373 109181454359034988050) (.w4 109201322345170648427 109206368777125276049 42402223738885901702 109237423709959142779)))) (.seq (.seq (.w4 78257632412715191113 109253647330446327170 109273390040975850891 109278426914909633933) (.seq (.w4 1347410085536465750 109309952232288599451 109314455992822139453 3247929403166821026) (.w4 109345775289483050411 93722994357745487741 109361250554868579762 109382010378790288827))) (.seq (.w4 109386514135765532093 103128762488749703758 109418039448339922379 6335147736420367821) (.seq (.w4 38538136907882085842 109453276053165489627 108882111521750302173 98652185008903470562) (.w4 109489289388304285163 5470457158744980973 93058714546589318642 109525768847653780987)))))) (.seq (.seq (.seq (.seq (.w4 109530630417847467517 99724042269977644666 109562155735809965579 76510238230255025677) (.seq (.w4 109577837784159096826 109598184812896763419 109602688568013923321 5057880436203498270) (.w4 109633393031516438059 109638717639912889489 75872979468063475542 109669706808207523387))) (.seq (.w4 109674746705640996413 38916441200741204870 109705725503465504331 5902804368649141837) (.seq (.w4 109721953590718676562 109742301099411029595 109746804855609772265 5571790109450079866) (.w4 109777785365250358891 109782833927508724477 98724127154239352062 109813812306845548155)))) (.seq (.seq (.w4 43823114055731939545 2608422104400266362 109850388315921628811 109854892071306697865) (.seq (.w4 109865338703082048742 109886417387185684123 109890921143205626069 1275357164458609162) (.w4 109922446454482976427 109926950215104612329 3545171651533388386 109957929350355664571))) (.seq (.w4 109962979287003564797 5787128499689881798 109994504600553701067 79401552486358892237) (.seq (.w4 110010009419416256210 110030533676552077019 8974261786229128925 1914869411065282274) (.w4 110065752820700856043 110071066502700467325 110081547013177871202 110102591814144016123))))) (.seq (.seq (.seq (.w4 1435236562533400317 8499132616040955650 110137785607011876619 110143124646377340685) (.seq (.w4 113430384757091014 110174439201515421467 110179153712308862749 110189620416259965578) (.w4 110210599115298094891 858776634295893805 1986928379503230770 110246708103911489339))) (.seq (.w4 110251211858021498685 110261686806395093610 110282737173747384139 110287240933091884877) (.seq (.w4 98778292120709932494 110317951719788691291 110323270005376728925 109820568238893697582) (.w4 110354795322980089707 110359299077725011821 110370321922480015334 110390002922919477115)))) (.seq (.seq (.w4 110395328149791220381 110405784402293341822 110426848725799452555 110431357215269240717) (.seq (.w4 99660195691389423406 110462102298403454875 108053456887017160605 110477813409033142178) (.w4 110498899173015994283 110503415365488131989 7535365319463709538 110534124158317674427))) (.seq (.w4 2588161369316310885 1986930853423252910 110570752120456396747 109611703189028751081) (.seq (.w4 98643186330928829110 110606998820802445275 110611502581137850333 7535366144103721826) (.w4 110642210549380857835 1435240685139967981 108055710101893201906 110678213507878666235))))))))
def a15 : List (Nat × Nat) := [(11913,348491516764097272539949279913582075912221),(11914,7084333429808762855469),(11915,348491185126484698340800272990073950961728),(11916,569521637376473606172043280448),(11920,348481049032778284546415930737442706235421),(11925,73753182918168641715994824),(11929,616563358758606055433085067328),(11930,5050887025882708568235579473600576),(11932,315820089974685951620596972476620557778989),(11938,42041825426313260533477141845514551360),(11961,105324997699567628398569028201159488448284528633129261507400671257),(11963,41209962371781271015137241919645982765),(11974,18883091484814613009005920446141444858489778350352300214059064),(11975,567042432346038999026261426240),(11992,2576165630471934193042147741245465),(11996,12856681452090980989336665639150895577296981924116400045269017),(12120,105321934455529316264824388578510491243763851522449685990047293469),(12164,1569464768462890809753075723206449508237862240515241877533),(12191,611613714479903276966477692992),(12272,17500117008862273892972791000052109308096930560658667468968586814710155775247832414923236596622106653),(12276,1839181738788750002366216809766119333222423457157832015901),(12287,3885806559005310350115880484011225827590262522288453431343127113861223314513813905437)]
def s16 := carry4 8 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 8 (evenMask 3565) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

def p16 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 110683560724982925693 110694818865059111278 110715086036274954251 110719589790475141133) (.seq (.w4 98445029046844570482 110750271101920788507 110755618868689158173 38222895104526271194) (.w4 110787144180421017643 110791647940679831421 82132991746268639974 110822370339965812795))) (.seq (.w4 110827677012578797949 95580740508476940654 110859110246132138059 110863706084402839629) (.seq (.w4 99724052440537761318 110895231402110009435 8929232389229822045 103128774033709908066) (.w4 110931143444760019051 110935764228275703037 109568921775729716058 110966470066167791739)))) (.seq (.seq (.w4 110971793298496471165 38538148727722257662 111002514325071118475 111007822372073638269) (.seq (.w4 38970494566829826414 111038511236254974107 107413950140017055881 111055015575804625058) (.w4 111074821714411176107 79410567935473533101 82538317911771971634 111110592950833430715))) (.seq (.w4 111115909587770589361 111126390235686896818 111147434902171074763 111151938657608581325) (.seq (.w4 111162640927898380506 111182658310176424155 111187967727365308637 111198435528942682730) (.w4 111219089391014297835 111223996803467446653 98832342463118483822 111255445705061482747))))) (.seq (.seq (.seq (.w4 94524649659323695357 93662210365777166594 111290996214524461323 111296054945350729997) (.seq (.w4 111306469143447775990 111327578134613770523 94299470224199303453 111343179981275432818) (.w4 111362765049325338923 111368113091063335645 79088562796246244350 111399638404611359035))) (.seq (.w4 111404142158635909437 111414610991128685414 111435667479882023243 111440171230908694861) (.seq (.w4 98571135334011022074 111471557670450938203 111476200306760264569 111487328498305876670) (.w4 111507725624402952555 94524651583469044077 78395009553151213938 111543676081229971835)))) (.seq (.seq (.w4 111548258449517494653 38312973144433797878 111579226590692950411 111584287522457125117) (.seq (.w4 107857388303427747998 111615812838417416603 47263877912971231645 2707515040202670498) (.w4 111651841910966501803 1435248384917422509 78106780276519518642 111687029582634074555))) (.seq (.w4 6335165051180466621 38222902251406410178 111723900049739661771 111728403806943494605) (.seq (.w4 111738878479374920958 111759389679812788699 111764432881951967005 39384831505027959358) (.w4 111795958196788707819 111800461953850935549 5571805777610326422 111831760772107780603)))))) (.seq (.seq (.seq (.seq (.w4 111836491021929464317 111846901098763692914 111868010089929687563 111872520097648871805) (.seq (.w4 5815000707248333166 111903787438313751067 111908549169547838285 5815000982128296002) (.w4 111940074483150930475 111944578241446806653 1590624806534775378 111975305451096162875))) (.seq (.w4 2633208360790150981 3500151323419918914 112012132626858164811 112016636378961199693) (.seq (.w4 112027792270739549030 112047599577577210459 112052665457143712509 38222905000206445822) (.w4 112083398164351205995 4101382659817914989 41870820973256557170 112120219840676545147)))) (.seq (.seq (.w4 112124723594759291517 112135610930721342546 112155435829745074827 94587706925093536397) (.seq (.w4 112171201847236627122 112192277989703729819 112196781743458271901 82538326433052119866) (.w4 112228307055909978795 112232810812313223853 97751486249189639026 112264336130136261307))) (.seq (.w4 112268839886616038593 112279262399776598794 112299568197698503371 112304868960436522541) (.seq (.w4 112316127581548971538 112336394271974933211 112340898026176692957 112351310854128273274) (.w4 112372423343558279915 112376927102240080621 4553996659904626922 112408452421872960251))))) (.seq (.seq (.seq (.w4 112412956170044359421 2941708268186020606 112444481493006467851 112448985248032402321) (.seq (.w4 112460106017874553654 112479942942806688539 112485014315602854685 38358016287587582682) (.w4 112516539631403713323 7488092877971309357 58299955712464175922 112552470921667068731))) (.seq (.w4 112557072463729266557 41042162215260393010 112588039985388766027 112593101535628232477) (.seq (.w4 112603567958612920482 112623812733639508827 63413793875359482717 112639569817599132514) (.w4 112660647885000590187 112665159673192956781 46194281013612285562 112696579306523116411)))) (.seq (.seq (.w4 112701188751325135101 112711629610664509598 112732564054359589771 111890541092467426189) (.seq (.w4 112747673800848360338 112768327662919926683 112773246895123073277 112783649821311287702) (.w4 112804758812477277099 112809275967022041469 93247061850692952430 112839952599136519099))) (.seq (.w4 112845305032468644797 112855722808516166162 112876830354423595979 79284480884108739533) (.seq (.w4 98886398303127126994 112912859428467426267 4101388981918024669 112928244465184719842) (.w4 112948089292856673259 112953392254617913597 46194283212652331414 112984809682691605499))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112989421324721243133 5571814848650429146 113020946637909574667 113025450397254075405) (.seq (.w4 1392474669330613146 113056975709521232923 46426219383623566365 2707526035402828058) (.w4 113093004784073622571 47813328343851119893 38114319774528750642 113129033853798368315))) (.seq (.w4 97442996512353962437 113144001563196295530 113164780494715536459 113133537882788906061) (.seq (.w4 39610022206716691538 113200521082251166811 113205595757910690557 47238937250395761918) (.w4 113236860903623935083 113241624828892726381 509770791646020574 113273150145472676987)))) (.seq (.seq (.w4 43156607703550005117 99751092455262307458 113308328884555662475 113313682967052469389) (.seq (.w4 113324941182403216338 113345208284746531995 113349712044335875229 38970512434030068442) (.w4 113380383042623947947 113385741113036162221 46193786164702240906 113416760453550490811))) (.seq (.w4 113061482219114859773 58299962584464278722 113453295500386813131 6335178524428387533) (.seq (.w4 99724072231898105042 113488501319524336859 113493828333102434685 113505086541898097006) (.w4 113525353644448990443 7488100577839989997 98814345656929273074 113561382722625258747))))) (.seq (.seq (.seq (.w4 570571822958167293 111037115320492803330 113597411788309841163 113601915547991983373) (.seq (.w4 113612349536190990762 113633283979886118171 113106519862835201309 113648376134188844322) (.w4 113669325283851945259 113061484142410384685 113684422523395949874 113705076385467516219))) (.seq (.w4 113710002764496240893 1392479892050722974 113740957710491501899 6335180721769203021) (.seq (.w4 99724074430938137938 113776731695692825947 113782060908294179197 38420550049420190062) (.w4 113812747848329643371 113818089978985225209 7651962411748869486 113848758157958628731)))) (.seq (.seq (.w4 5470490419059272465 113864566508501249926 113885644022110406027 93398769819452197957) (.seq (.w4 113828828669748888950 113921672817023829403 38184638658422553137 99796133399376086434) (.w4 113957131592129496491 94056295910410077613 1923906572240437962 113992909013304657339))) (.seq (.w4 94047288990436706453 114009204445645030850 114028927777282115019 114034264407174596045) (.seq (.w4 114044663214606533726 114065682526855415259 47263896606868817373 41042173760220612066) (.w4 114101818794538878443 114106322555384909181 8120860759022242442 114137262037386577403)))))) (.seq (.seq (.seq (.seq (.w4 95272269182208875669 37781568179764381046 114173055196020262411 99703811492396969617) (.seq (.w4 4832992375438459514 114209754489638536731 82527082788487474453 38213788537109482122) (.w4 114245882240451659307 99748848036639713669 7156823463606224426 114281960789271823931))) (.seq (.w4 98028473253929731645 7544401381118840298 114317153891994748491 43156615670647268089) (.seq (.w4 3554137825516373586 114353192310590850651 113917173288821638557 8255967236029549766) (.w4 114389206539056105067 113917173563610416541 617862268011285074 114425213620720420475)))) (.seq (.seq (.w4 113917173842915935645 47545370385213967118 114461818974149199499 113917174117673256349) (.seq (.w4 78214883847609141898 114497860209393452699 113917174393283593629 93860388953096364806) (.w4 114534011739397867179 113917174668408440221 100543730800116279666 114570193505984104123))) (.seq (.w4 114574700490071509433 38222924241806691862 114605389079374907083 114610729555306268365) (.seq (.w4 114621983235280604214 114641679215596062427 107332912836761143005 47239131245562480354) (.w4 114677701622675719915 107864337865521284845 39114637792666076118 114714193175427860219))))) (.seq (.seq (.seq (.w4 114718816777667388325 38114838950269829822 114750342095274428171 98857139160515135245) (.seq (.w4 38943501556586039058 114786242386919081755 114790874914848288389 39195703410598757334) (.w4 114822400237045991211 98136563774329236409 114838158285149751090 114857850211985966907))) (.seq (.w4 114700803474224105277 39123646366320862090 114893942298649478987 114898962137162237681) (.seq (.w4 38340020306038375310 114929673472612419419 114466616847814674161 2644335934032448566) (.w4 114966516522360162155 9082385837761808237 1590647896455169646 115001694576584083323)))) (.seq (.seq (.w4 115007049352822441853 114865185380482564802 115038534881934231435 115043078424743430029) (.seq (.w4 7796608732731721546 115074603736014440347 115079107496657046669 82493312427178757922) (.w4 115110355462501091243 4452686523997669293 109812148041688205122 115145842956203902907))) (.seq (.w4 678670305327892413 115161867084050122690 115182445073165633483 94335528437591885773) (.seq (.w4 38484137486995819242 115218133646711113691 99694812269060081629 115234480549939562454) (.w4 115254748688592586731 115241238451357796333 39411879766152628210 115290778167471163387))))))))
def a16 : List (Nat × Nat) := [(12634,75567051303465599098331314),(12638,76473561115160293802188948),(12639,9003042556543233237125),(12640,5192923326320853190799326675075136),(12642,2854756753676519707004239083240205613525180445),(12643,2854756753676519707009680577949835719531110429),(12644,23386457239889351129126272385188229588166015000605),(12645,2854800310317986660277795042600742826614726685),(12646,23386457239889351129126272385188252106164151853085),(12672,31903926332874142059528258755603529792),(12674,2854782615634906771477694947530994386387410973),(12675,1031424932129742981),(12676,77380439965314854671294528),(12677,1139531116745236628),(12678,584376917405050183971584909376),(12679,4056957347136296013556411710603328),(12681,90673605890154397195124777),(12682,113643491687312470307176489),(12683,1569464773669523846585139201385004870796595570504532000797),(12684,40545916528975647601986088254873690176),(12685,316951037916325019645416603673),(12686,5030646706240281920277636046848150),(12688,191582406117988587701073505900779246309821294810832925),(12690,1040457422299537541),(12691,15938558895668379115565),(12693,39216871107067534956531653285767544877),(12695,316949223199317430554182492182),(12696,23386167326118049439778728685523998252295015178269),(12697,23386167326118049439778728686741627485693770276893),(12698,2854756753676519707004238234689974374326607901),(12699,2854756753676519707004237017119294917016002577),(12700,23386167326118049439778709644315068955286487310351),(12701,2854756753676519707004237017119294917016002585),(12702,2854756753676519707004238013329045489811955739),(12703,23386167326118049439778709644241263957995801468947),(12704,12856681452090980989332577432296359601762648583414845347700756),(12705,191579482735559061010931115779670863339683065916366877),(12706,2341844765925813734632564924831079055758861617973969625117),(12707,1741106513906385302156092890101487242323904350480633069585),(12709,19184392322464266114109971864236516700631572510941353026592797),(12710,12856681452090980989332577432296359601762648583419243662745629),(12711,105321934455529316264612474325372163270473783036287979959519354909),(12713,12856681452090980989332577432296359601762648610436443111923732),(12714,64235492534199420179945245611640212164615785736868011587693537025308800155652),(12715,19184392322464266114109971864236516704257981034903766359679005),(12716,1569419122569699827799386893571058377939517446457148121117),(12718,309066676390769525521118158715540862425885684789485597),(12726,105321934455529316264612475687498653385387287793618200335657279517),(12754,69218862436278007159980096),(12761,7068035375593030933214866643615642738529465608970511160906806741753397277),(12764,77380439965328049347952704),(12766,1667546727944822636954892232728942923053524775497099231240),(12769,12856681452090980989332577598571622868022792597899130163142681),(12780,7068146595246311394403766324496350896190454234402614729775552796073205789),(12788,86398822239470460774685997321316926948106105583813257002383441029508391739412),(12792,2329564599992772233108806145833397874707913816434287312956),(12799,47373924030129735248260894166146464560844477997931933162953218937379847596572869484945437)]
def s17 := carry4 8 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 8 (evenMask 3565) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

def p17 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 115295281928050886625 115305700797157656394 115325988934174033931 115331310993353787405) (.seq (.w4 82493314351338786594 115362836317588342811 115367340069717592093 38195908691402600326) (.w4 115398041717852784683 570585845054836605 115018311409968531506 115434614631506823227))) (.seq (.w4 115439398214817335357 115450657042917625058 115470923526896797771 39013312814049445257) (.seq (.w4 114378800812641912474 115506944015263254619 93083530210771257437 115522522222424934498) (.w4 115542384917160839275 97397978931807438365 7301216622041024626 115579010746878183547)))) (.seq (.seq (.w4 94272481059911551101 115594369809746151554 115614454880708774027 115619543568719595661) (.seq (.w4 7283199406037190158 115651068888574773403 115655572647040558237 148980276063519626) (.w4 115686896273028466859 39986091976235993261 115702031102126246066 115722968157161441467))) (.seq (.w4 115727630790838486441 6706742845628089186 115758570068793018571 115763659862737471005) (.seq (.w4 114171637428822870314 115795174597544036571 115799688934636389501 115810070970103664430) (.w4 115830331756768315627 115835718005316438253 115846146290210442346 115867243321100519675))))) (.seq (.seq (.seq (.w4 115871747078434375897 6706743945148105570 115903272396073388299 115907776150333292797) (.seq (.w4 2004986209053313786 115938753911194831131 115943805222232262989 38358042676067975746) (.w4 115974486114954299691 115979834287639021869 115990276527860139534 116011356794284853563))) (.seq (.w4 114205416314305292925 93508927999781554498 116047192145978902859 858821167096318285) (.seq (.w4 114531927598052591954 116083417749116340571 116087921503487969629 38484144565154349162) (.w4 116119446827475585387 116123950575096482157 116134911441346931582 116155194286963607931)))) (.seq (.seq (.w4 116159979646978673021 116171234838764719010 116190680543715838347 116196008718899136909) (.seq (.w4 116207266247125893398 116227521398793488795 116232037792952928669 42276176550920340598) (.w4 116262998034818976171 6479315148842256813 116278477217214679474 116299592180231227835))) (.seq (.w4 8929273625454595749 115630807831291021762 116335604834919172555 5182279005822568909) (.seq (.w4 36997126213260462546 116370809891572599259 115538484554213149149 116387235341162957282) (.w4 116407376143493810667 116412183155666373101 239579003444137810 116443708467827100155)))))) (.seq (.seq (.seq (.seq (.w4 116448212228817864365 5283610860979093754 116478864259359623691 116484241300716833257) (.seq (.w4 116494938827301719430 116514897042110335515 101316118030612959101 37313211960598120122) (.w4 116551795690266872363 116556299444514718845 6580648378301825210 116586950650422807099))) (.seq (.w4 76681428614514526781 116602738864305392194 116623262915285404235 116628357583803304525) (.seq (.w4 39411890211592751042 116659295491877685851 116664386655718525533 39934308043247733986) (.w4 116695911976789527147 6479318451845072061 116710840373653457522 116731941043262114427)))) (.seq (.seq (.w4 116736444804009558205 7031009715438881302 116767129201424910987 116772473875908545353) (.seq (.w4 38195919411722732226 116803400784357280411 116349135785815704189 38358049273188108962) (.w4 116839433979424852651 1435287962216876717 116855768306989058738 116876046754559216315))) (.seq (.w4 116880561091605432701 116891797104010068398 116911254628711189195 116916590162438044205) (.seq (.w4 98607205912790568786 116947977286108498651 116952619228987654909 3049829294123436750) (.w4 116984144552496646891 116988648307146662761 116999343978461447550 117019579407639169787))))) (.seq (.seq (.seq (.w4 117024677374666263293 75962934637930365490 117055600508078836491 117060706451100318345) (.seq (.w4 39114655934746331462 117092231767444867867 62738288020478540353 117107701742738254330) (.w4 117127678648677223211 40715686117667281913 98994443394025914410 117163694458284460859))) (.seq (.w4 117168793662752837521 39177565523328016846 117200180171106339659 38184663676853461865) (.seq (.w4 39177707429049574310 117236348055008234331 117240851809502528865 37673505428387808254) (.w4 117272377124040395627 117276880877911329645 117288139503606579830 117308406196021676923)))) (.seq (.seq (.w4 117312909954393089017 38538197106602955446 117343832396075813771 117348939019526130573) (.seq (.w4 45545798401671432938 117379630089496611739 117132766519058287429 94337261783479143330) (.w4 117416493415842630571 117420997165906709421 8021806856180468458 117452522487726918587))) (.seq (.w4 117132767064211901373 6309851240097303490 117488551558305205195 94200438041127701213) (.seq (.w4 1104278378299444178 117523745277580856283 8875239771254606813 117540190312222084066) (.w4 117560434743651257323 117565113453119851501 39105652583811662814 117596032806992137211))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117601142529584843717 38313019324274459354 117632667847208651787 117637171597420055377) (.seq (.w4 117648426717902932394 117668151698807507995 117673200673382730109 47788410352616524526) (.w4 117703828926985587755 98929219292636695597 117719649920058525382 117739891602707631163))) (.seq (.w4 117745258817180664677 97337197140112221218 117776184213800930379 117781287889079648829) (.seq (.w4 94337800063163450266 117812813206724987995 117817316956364393565 5571851682570977910) (.w4 117848842278589877355 117853346028706909293 117863747584676252686 117884864547301543035)))) (.seq (.seq (.w4 44210485200025813245 122496683212670834 117920291018109013131 117925404176675504509) (.seq (.w4 117936452035152880038 117956929491888163995 117961433248360090781 94662060610734169130) (.w4 117992932452825484459 117997462315898031277 8292027231902811774 118028156819651873979))) (.seq (.w4 118033491387656490173 118043859683944303086 118065016703496670411 114259475179515987549) (.seq (.w4 118080459471097613522 118100725961478819035 118105549536170363125 118115918377498101366) (.w4 118136191327487053035 118123564203199745261 38538203428843080946 118172495071157603579))))) (.seq (.seq (.seq (.w4 103126577721106550013 3635306591601741058 118209132991260314891 117132772834742160653) (.seq (.w4 118224035554886864146 118245152517512154395 118249665817342692637 118260809408474665662) (.w4 118280348984230989099 117132773384497974573 3635307416241753394 118317220206950927675))) (.seq (.w4 118321723967564155261 118332979633739188974 118353219460963421515 118357753032709295161) (.seq (.w4 118368113359575732926 118389248876459773275 118393782104485055837 118404498054766792546) (.w4 118425307426613546347 118429811176373538157 118441060252366291674 118460460533743275387)))) (.seq (.seq (.w4 118465840255160029053 118476237134034260002 118497354096659582347 94200445737767849293) (.seq (.w4 39177717324729732498 118532789363560074651 118537898394280316317 38114868087550263858) (.w4 118568566028820991403 117132775590098422909 118584349913376542130 118604900421355097531))) (.seq (.w4 5470526703897726397 116981905311822433730 118641332051670912459 118645985608073499377) (.seq (.w4 117630423933043757090 118677510925718310363 118636978690181615069 118692372532765314530) (.w4 118713507431174032875 8929292042414902065 46194327193452989938 118749560623609335291)))))) (.seq (.seq (.seq (.seq (.w4 118754072830351772029 37241171409120447214 118785598147995553291 118790101899919281677) (.seq (.w4 3635311264561810158 118821325534568042011 118826130972467842589 8598278328804052730) (.w4 118857656290645298731 7722328441799621205 118872553901265964594 118893670863891254843))) (.seq (.w4 117132778059328179773 118908609086566092354 118928874814113500747 118934218182932876877) (.seq (.w4 118944615687196118866 118964851253812842075 118970247261745578621 118980613079416344366) (.w4 119001471519370169963 119006276333644590009 119017534611159648230 119037801644519247483)))) (.seq (.seq (.w4 119042305405277228669 42123075604230048318 119073241797280059019 119078334472900628109) (.seq (.w4 119088751422403920978 119109859788401069723 119114363549341468601 113883432616511572114) (.w4 119145732530184048299 94524709852297350829 46194330492013039282 119181917932475829947))) (.seq (.w4 119186421693139407425 77449312180844267518 119217790536543030987 119222450763991404237) (.seq (.w4 38538211675243195126 119253358638192053979 117132780806201462493 3635314838001864418) (.w4 119289386748018347755 119294508908836292989 2203170431378049774 119325188285568044795))))) (.seq (.seq (.seq (.w4 5470532194933198589 116981910809422515970 119362063298385334027 119366567052634279449) (.seq (.w4 5571317526168486538 119398092363655728923 119312524131845328669 119413850553757650722) (.w4 119433502966894743339 119438625196152736877 119449291593094172390 119469291589344612155))) (.seq (.w4 119474654267124272957 90014357340247951914 119505289119003758411 119510683340230118109) (.seq (.w4 82340223850088630502 119542208657172385627 119546712409731551069 7652527904656328198) (.w4 119577350286458670955 46192081949795077997 119593999280506851186 119614266794802073467)))) (.seq (.seq (.w4 119618770555913424765 119630027184174665134 119650295866933825419 119654799627670835085) (.seq (.w4 119666039351082369654 119685704546042171291 118808123165922086813 97760508773321854882) (.w4 119722333607692521387 77537136460905578717 119738076741598367666 119758342063748468667))) (.seq (.w4 114475660874142764989 9129710231713877694 119794285167582040011 94993089160906330061) (.seq (.w4 119809325369960353746 119829810800594440155 43156657731365294045 94337261783621750754) (.w4 119866428179933745131 119870974054520115181 38313036641714716706 119902306550020231163))))))))
def a17 : List (Nat × Nat) := [(12982,42540427871885338562557336625215307840),(12983,42540427918929780913335732276692910144),(12987,348481049032778284547338403049117004931101),(12999,42041642864814950303445999591091241024),(13000,2854756753676519707004237017200363009648959517),(13002,42539190550806098744238873945408217129),(13003,18883091439165705437445853971922533859191835008879457741381661),(13004,348491018303598853196496940985934470783005),(13005,9187577554574280941625),(13007,38053472055057526585336779939657547821),(13068,2596462902611235537210054384361492),(13190,1569446809530771287618016937739283688018451811256580251677),(13289,1569446812545151868453725937200278594098381329821260390429),(13291,332153643728872816852410164626594427199552),(13296,862797287059696158839705389673445604209783745273400497560687927885853),(13305,2136244752058094630490545864169051080656976848160785494124627269155259098325767959021449883492381),(13311,189338544452337114766280026998562052896462951969980461)]
def s18 := carry4 8 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 8 (evenMask 3565) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

def p18 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119907003124450906109 119917711034344686586 119938528442310119435 119943032203007807501) (.seq (.w4 5571867900491203538 119974557520505262107 119979061274916686205 45545818467911781102) (.w4 120010586592559943723 120015090342481416237 2122111135685427930 120045749455463567419))) (.seq (.w4 8929302206298771517 119765140876737564738 120081745473294225483 117132787128393322573) (.seq (.w4 120097532999982043218 120118649962607333467 120123177557988999341 39384895277188909750) (.w4 120154702873344266347 5902884088022082197 8499209307562102898 120189818876376305787)))) (.seq (.seq (.w4 44669869953106366589 103137852152005709954 120226761023784931467 120231264778209481565) (.seq (.w4 120242522849566130994 120261887946571042971 120267293850108463569 38313039665394748806) (.w4 120298193064608059563 120303322917238001837 2122113334725494374 120334848233175699643))) (.seq (.w4 120339351993873387709 5571870924171248594 120370877311370842315 120375381065805334909) (.seq (.w4 77170003723145890542 120406906376533233883 120411410136187028029 5418749086600679170) (.w4 120442077836286808299 93768115015740346605 98994542418984882418 120478939307207479547))))) (.seq (.seq (.seq (.w4 93723079294390685949 120494169793816822358 120514702709609386251 120519497348616605965) (.seq (.w4 120530730479587821994 120551022664355598619 120555526425092608285 120565869977860441006) (.w4 120587051742947103019 8929306331893780781 114486926236659405106 120622205328717697339))) (.seq (.w4 120627584564320325949 120638816870651019894 120659109880046211403 118808130594306576717) (.seq (.w4 120673956368923677010 120695131468226285915 120699642712839441117 689971676901671730) (.w4 120731168030546645355 120735671784775143789 38313043238834833554 120766303543091188091)))) (.seq (.seq (.w4 120771700856693985149 120782042759986859970 120803173603946451339 120807729928529039757) (.seq (.w4 120818973637578982354 120838375911820808603 5470543746514602801 116981922354382688674) (.w4 120875284318117351851 120879788072390885629 2203182526098231206 120911313389921423803))) (.seq (.w4 120915817137463677373 120926195331466398122 120947312294091739595 120951846209565538921) (.seq (.w4 2031461487271101338 120983321506061930971 120987875287695624573 120999104840861666030) (.w4 121018494195841815019 121023904359986760957 114288667522644234702 121055377382117134843)))))) (.seq (.seq (.seq (.seq (.w4 77861405799404589565 121071041969661020134 121091458742852702731 121095962499142177293) (.seq (.w4 6616711810201289978 121126579075076510235 3885278876720169405 121143203330113065506) (.w4 121163516892945764907 121168020640939954733 121178361726241786658 121199544247247884859))) (.seq (.w4 121204049714663969341 38925536361597256578 121234940481485591115 121240078786536198733) (.seq (.w4 5571877796171367030 121271547965220246107 98785131317524484701 158551318952071778) (.w4 121307633173904675435 5470547316287263341 116981925927822742130 121343662252586357371)))) (.seq (.seq (.w4 121032914032907807957 120962188944138490498 121379638548171510411 7560218092043555469) (.seq (.w4 121395120960382620306 121415719915592274587 121420224150875410301 121431482634548990466) (.w4 121450823679736992427 121456253222774428149 5571879445451375570 121487778539105866427))) (.seq (.w4 121492282294673342717 121502671476966188322 121523803282998481611 121528311366572312957) (.seq (.w4 121539536796177582830 121558910205804860123 114448653027225896637 121574678493473460962) (.w4 121595861014479557355 8929314032800551661 5571880544971444978 121631894826693350139))))) (.seq (.seq (.seq (.w4 121636398582269214973 121646786665050432802 121667918471082726155 121672427654168185213) (.seq (.w4 121683651984261827310 121703025258884420379 121708456725635709541 5202586200167073302) (.w4 121739982043717751595 7488163247884129069 120945096898468827954 121776011108849210171))) (.seq (.w4 117132800054139867965 121791323378405004098 121812003422597206859 97470084349592120737) (.seq (.w4 121827588158109176658 121848010916580479835 121852573012091786077 117090016442079676894) (.w4 121883460820729516907 43354831778617807725 1716801462982321246 121919198522047124347)))) (.seq (.seq (.w4 121924631157405385085 3887536758254913162 121955949011012866955 113800137704564592509) (.seq (.w4 45545833586311958118 121992185545440285595 121996689301258936957 122007761142833661466) (.w4 122028005574262838187 122032718372701787053 38538233115883473158 122063604805834822587))) (.seq (.w4 1435327826310779793 38970577511882085314 122099635320842802123 122104776516955803517) (.seq (.w4 230615235230094206 122136239093725713371 98785137914594251741 114369844466187949026) (.w4 122172330899429577707 7488166546419012589 120945100197028877298 122208359971611661307))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117132803352674751485 121548582821976527874 122244385820489470987 122248892804551726021) (.seq (.w4 121548583096856531790 122280418115120190491 98785139020343858205 58300030204945290274) (.w4 122316447187419714603 5470555016515081261 116981933624462857266 122351544636055671867))) (.seq (.w4 107369000460359617329 4544445409133515842 122388505337423647819 47101830521767613177) (.seq (.w4 89816221221923983182 122424534405049144411 122429038164046563185 6445585194921378810) (.w4 122459636868274377835 122465067229278164077 122475755622840010170 122495952088074474619)))) (.seq (.seq (.w4 122393009911887615101 116981934998862877826 122531979167108617355 122365988593903389489) (.seq (.w4 7589252453760947346 122568650694779917467 122573154449736127645 1635741892409705466) (.w4 122604679764935103659 122609183523541352701 95511094729033370 122640708834374112443))) (.seq (.w4 117132806646630503613 122656355011917698242 122676737906388423883 8929322279208015053) (.seq (.w4 122691929573197534418 122712766984972063963 114457669022307374301 122727613192286941098) (.w4 122747927030387627243 122753299811137224957 114513964327223823210 122784825122092668155))))) (.seq (.seq (.seq (.w4 122789328883036193297 1491628353613908770 122820249331854136587 94335586712189403517) (.seq (.w4 89798210121974600978 122856883267659552027 122861387021842961693 2203197644498419814) (.w4 122892912337682093355 122897416098733131429 38538239713003609038 122928295934340289851))) (.seq (.w4 117132808843747972413 7283258573932385602 122964970487377220939 122969474235827541325) (.seq (.w4 122979836761666896462 123000999553544148315 122365992167343411961 116981938847182935394) (.w4 123036387341925274987 570644118346441169 98553209446862869874 123072992283039290747)))) (.seq (.seq (.w4 123077561453847565693 5860122191203310650 123108439919445595531 117132810218137507213) (.seq (.w4 123123951949751178642 123145068912376468891 122365993260119545245 123160758170212554146) (.w4 123181144913028502955 123185648672445872725 7508440479460885206 123216251707479741883))) (.seq (.w4 123221677745823830717 117098967566321074806 123253203056335705547 123257706817722777981) (.seq (.w4 48220981660650197694 123288590570340144603 123032527106276644317 6445544719199950306) (.w4 123325261207273395691 123329764961520765745 123340902155317808290 123361290272428971515)))))) (.seq (.seq (.seq (.seq (.w4 8929327501888247293 123376476716597696002 123397319351012611595 123401823104945411597) (.seq (.w4 114441275201232491746 123432408615406982683 570647143295796901 123232938428533233186) (.w4 123468461464244901419 123176643673710188053 122719528345893000754 123505406562364741179))) (.seq (.w4 123509910321015558013 123521120632335944430 123540548745100973643 107369009531399754821) (.seq (.w4 123556312907166701138 123577456945265825371 123581968457885600817 123592595828812678062) (.w4 123613493775304414827 123617997529892574829 123628677127513968058 123648637953662703227)))) (.seq (.seq (.w4 7488177820216907357 122548392934452942466 123684900671782573707 117132814616184018573) (.seq (.w4 123700412702088156818 123721529664713447067 122365997658166056605 123737218922549532322) (.w4 123756966580340315819 858879993367529173 121341429058957661874 123793617632764286651))) (.seq (.w4 123798142889376405181 5571897312651640882 123829668212902123211 570650166975834973) (.seq (.w4 58300042024785467090 123865697278867723995 8929331350255487793 123880879874892551906) (.w4 123901726357568804587 114241505311164520173 113535388918639830 123937755429161064187))))) (.seq (.seq (.seq (.w4 123942259183803173245 37763554812617476846 123973784496462550795 123978288255702186597) (.seq (.w4 39195773504999801514 124009165067652355867 123951266932817963301 124025575467677308706) (.w4 124045341130512062251 124050346394523064109 124061552587651826294 124081871710248949563))) (.seq (.w4 122366000413330429757 124097506892760143682 124117705827431929675 124122404538303698765) (.seq (.w4 124133610181693986474 124153347532104324955 5470569028572731229 7283267919852525410) (.w4 124189958932743772011 124194462687095950589 124205593283823327050 124225932823008302971)))) (.seq (.seq (.w4 1903718673243474377 5814866430110128002 124262017069934630795 98902247722648917893) (.seq (.w4 38322077376329996178 124297391939127531419 124302549897784907677 43113907654732156466) (.w4 124334075213447354283 124338578969687545773 39384927438149388862 124370104288796661691))) (.seq (.w4 124374608043843573693 5571901710731710114 124406133357320787915 7488183592264980429) (.seq (.w4 124420986443486123986 124442160855593965531 117132820395539038845 124457923711989635042) (.w4 124477534549843302379 124482695262287695101 39384928537669405246 124514220576384145403))))))))
def a18 : List (Nat × Nat) := [(13431,20941980808372536727983992902612894558280040331709596825886749),(13791,348487196773110971563362342540636164792349),(13793,34349258358412742033488573708472755538895699378212),(13823,474340490383455363142294794615713245472565994104747729801690900262274650828120084)]
def s19 := carry4 8 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 8 (evenMask 3565) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

def p19 : Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124518724334186662141 77170129686187923326 124549363857783707659 124554753406085628541) (.w4 124565103830593571242 124586220793218914331 124590782477984643649 77170130235947924198)) (.seq (.w4 124622307788819453995 5182342232763321137 124223739417594878002 124658336860364003387) (.w4 124662840621782534525 8183912116492618478 124694365939434182731 124698869693681502589))) (.seq (.seq (.w4 124710070934030961390 124730395004375849051 124734898765551163485 116981952041423105238) (.w4 124765516639727442027 124770927837479440253 124781239229324594502 124802096500033378427)) (.seq (.w4 124806956909378459769 39384931011589442110 124838482223455983755 7488186888482510989) (.seq (.w4 98778403172231600274 124873621106827909275 117132823687154948253 124889360804759918754) (.w4 124910535216867760299 1435349535051536557 124925391800804235442 124946508763429525691))))) (.seq (.seq (.seq (.w4 124752914806551140541 58299154306650003650 124982467054267455691 124960080671109022333) (.w4 124998301310199453906 125018627579567593691 5182345255975704797 124223742441274923234)) (.seq (.w4 125054147444315183339 5470575907475085545 116981954515343169778 125090685729860933883) (.w4 5470576175416133165 125105533586886285570 125126707998994127115 117132825614627952909))) (.seq (.seq (.w4 116981955065103178002 125162662577945368859 125167247621283436829 125177608773114399766) (.w4 125198772671142353195 125203276700267053309 125214533809551104254 125233906122101020987)) (.seq (.w4 1435352015751141481 38259034403306920258 125270831082828912971 5470577556694292813) (.seq (.w4 116981956164623194450 125305946741990938971 125311363915963959677 6968024742096718574) (.w4 125342889226622654827 125347392987797969261 125358514788497231278 125378918298653743483)))))) (.seq (.seq (.seq (.seq (.w4 113836192613341641281 125393728778682673370 125414947374744918411 7488191288309504397) (.w4 38322086172490127762 125450976449309890971 117132828085201459613 125466737931319171490)) (.seq (.w4 125486071692242639275 5182348829883370749 124223746014714976690 125522132581259336123) (.w4 125374415960027189281 125537881350162274754 125558998312787565003 570663361139486673))) (.seq (.seq (.w4 2122153467206097362 125595092732045613531 125599596484189018589 39384937058949548746) (.w4 125631121801734707691 125635625557974899181 38322021438755572246 125666237255258921467)) (.seq (.w4 125671654630148594173 39384937608709538734 125703179945528449547 41346255486948527153) (.seq (.w4 38259037976746973714 125738312235333376539 125743712773665511965 120980885314990901782) (.w4 125775238089427049003 117123823366844492765 2122155116486122034 125811179963286739515))))) (.seq (.seq (.seq (.w4 125815770922549510397 38060880417782684154 125847023767476427339 48362864801054775885) (.w4 47572483105669175890 125883323594113735259 125752721070623087197 125898195708651952738)) (.seq (.w4 125918677359052118635 125923858131060054637 125934175921002907222 125955383451033721467) (.seq (.w4 77059802454268631677 125970531754013809282 125990463511823833739 125995916281369123469) (.w4 126006233721203497678 126027372330463976091 1903732417138842269 5905180727637367458)))) (.seq (.seq (.w4 126062828419365919403 126067974425172826797 41042265295261942902 126098838249811401403) (.w4 7560254106095062813 126114331657138789058 126135528808085379787 126140032569640241081)) (.seq (.w4 2095136267521934978 126170887253918931675 126176061634519554781 126187251611894418994) (.seq (.w4 126207586952164334315 107369029867406678765 117117071300324416242 126243545456187726587) (.w4 125293356657324907261 125556817276896729858 126279645096075516683 126284148857236097277))))))) (.seq (.seq (.seq (.seq (.seq (.w4 126295404935727994750 126314754914447973147 126320177928599821085 38259042649707004634) (.w4 126351703246726421291 126356207001034034429 8184004613006821802 126387726065213823803)) (.seq (.w4 5470586078035233585 116981964685903321922 126423761383528782667 107369031521672158029) (.w4 39510660853514820434 126459118386001664859 7488199253619956573 114369877451788442466))) (.seq (.seq (.w4 126495747928688352107 126500323288629903741 126511436293171239766 126531848599219395451) (.w4 570670782841936765 5571918203532008322 126567877671133043595 8497006401470389133)) (.seq (.w4 126583640397137752810 126602957115631000475 7488200360377188605 5571918753292016546) (.seq (.w4 126639935814926785451 107369033170518072237 8246392345892674482 126675964886531627963) (.w4 126680468648124762041 126691475962110821470 126711329723314789323 642729751414048285))))) (.seq (.seq (.seq (.w4 446823201984404434 126748023030699711451 126752526791922682021 98571252158012719810) (.w4 126783903675505105899 126788555863821649021 126799530536056261794 126819886361757277179)) (.seq (.w4 125653649025301011453 98697353497339157506 126855169002699938827 77447118889172130829) (.w4 98823454561785535506 126892139325258652699 8929354435020512285 38538270224684080162))) (.seq (.seq (.w4 126927491991361215531 7488202834297280857 5571921227212053554 126963291334049455163) (.w4 117132839637057592381 126979033231004720194 127000150193630010443 127004730295215458557)) (.seq (.w4 127015839451466094462 127036179884004269147 127040759367114424701 527609750134643542) (.seq (.w4 127072028773435235435 127076788439013427049 114559033309098067534 127107645184876403835) (.w4 127112817506023431293 127123164362007529542 127144342821403286667 98037578584426339469)))))) (.seq (.seq (.seq (.seq (.w4 82538440508253854866 127180002327117618331 127184875654710299901 8184010935246916010) (.w4 127216400965259943083 107369037568986111149 127231199625780059314 127252423928228011195)) (.seq (.w4 127049768208364264637 38051884213728107714 127287785046813105355 5470592944891550925) (.w4 116981971557903424722 127323563910330768603 127328991942306169677 114234776060087411258))) (.seq (.seq (.w4 127360517255296900331 127365021007130451181 78728396872778420014 127396446619896569083) (.w4 127401050079032564989 39466015596242454202 127431916383974382859 127437079153010859277)) (.seq (.w4 127447423535197078610 127468604468475125019 127473108229902075605 127484363964796558554) (.seq (.w4 127504633540183252267 127509137301739199789 127520242609760912010 127539752086386433339) (.w4 7488207500157967677 38259051995627183426 127576691684228652363 5470595148880338253))))) (.seq (.seq (.seq (.w4 116981973756943457618 127612621112615820635 107369040587873639773 127627549378360565090) (.w4 127648749827770735979 127653253589396925273 127664432289757976446 127684778907044863355)) (.seq (.w4 76735556477226113369 127700461155498475786 127720807978144816523 127725311731290660237) (.seq (.w4 82637524098136054642 127756837043538419099 127761340799894478237 127771916354607516458) (.w4 127792762218897137067 8451979751674660397 7157194893166566834 127828213222557801915)))) (.seq (.seq (.w4 127833398943719677373 127844554078472242034 127863953741373955531 127869428018802122189) (.w4 38277068868056662746 127900040056597044699 5182367239578115549 127916714408132140514)) (.seq (.w4 127936759484359302635 127941486164588669785 127951810750573316522 127973011482219830779) (.seq (.w4 127977515236487649625 127988691462947526526 128008956510219722251 128004537106090971169) (.w4 128023868344615493138 128045069626013572635 128049573380285585753 7454247662))))))))
def a19 : List (Nat × Nat) := [(14217,42539190555759067937794879333962424349)]
def s20 := carry4 8 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 8 (evenMask 3565) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854647028449655164394829361108608096873738275913728 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 14217
  rw [show get4 s20 14217 = 115792089237316195430841143854647028449655164394829361108608096873738275913728 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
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
  have choices : ∀ i : Nat, (115792089237316195430841143854647028449655164394829361108608096873738275913728 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=64 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430841143854647028449655164394829361108608096873738275913728 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430841143854647028449655164394829361108608096873738275913728 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430841143854647028449655164394829361108608096873738275913728 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=64 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
