import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 13745036271621))) (.fork (.fork (leaf 40133852209157) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 86321394720901)) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 112710479093893)) (.fork (leaf 112711552966797) (leaf 7527046280383705464964))) (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 79724190736521)) (.fork (leaf 97316511015053) (leaf 114908697059469))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 14844950634499))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46730922074131) (leaf 46730922074117)) (.fork (leaf 83418980840616371454885892) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136348821)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832446984211) (leaf 47832447049751)))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)) (.fork (leaf 118207768879251) (leaf 118208171548823))) (.fork (.fork (leaf 118208171532435) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551489900678) (.fork (leaf 7896026205551422750854) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 48929945346057)) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119309428072601)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 85232590957988797898440714)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 1286173)) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 103914654638229) (.fork (leaf 121506840682645) (leaf 103914386137229)))))) (.fork (.fork (.fork (.fork (leaf 121506572181645) (leaf 121508719730837)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)))) (.fork (.fork (.fork (leaf 1302559) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)) (.fork (leaf 105014166282391) (.fork (leaf 122608365609119) (leaf 122608365592719)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 35736342749213)))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53328528793617))) (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 87046201075363972919820304)))))) (.fork (.fork (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 123705863938201) (leaf 123705863938193)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 8265006124671624741008)) (.fork (leaf 1335331) (leaf 87650737709102135901454371))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 55528357404677) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125906229436579) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (.fork (leaf 125906229436549) (leaf 1368103)) (.fork (leaf 30239724199971) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))))) (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 127005338443943)) (.fork (leaf 8486322024707295297670) (leaf 101716168335525))) (.fork (.fork (leaf 128105521160359) (leaf 101716705222821)) (.fork (leaf 101716168319113) (leaf 128105521160357)))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 128105521225897)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 102816082665643) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 33538393350181) (leaf 59927477755949))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 131403519221931) (leaf 105015105904807)) (.fork (leaf 131403384971431) (leaf 105015105904783)))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 35737416622125)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416622097)) (.fork (leaf 35737416605713) (leaf 97318524526761))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (leaf 1466419))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 133603213615283) (leaf 133602810945699))))) (.fork (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))) (.fork (.fork (leaf 101716973740197) (leaf 101716973740181)) (.fork (leaf 103915996995733) (leaf 103916265447589)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 134702591025317) (leaf 103915996881045))) (.fork (.fork (leaf 134702859460773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 66524816023577))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 1531963) (leaf 103916399583387)))))) (.fork (.fork (.fork (.fork (leaf 105015911276715) (leaf 105015911211163)) (.fork (leaf 138001528610987) (leaf 102816351084699))) (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570745373) (.fork (leaf 103916399665325) (leaf 103916399665309)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139100906021045) (leaf 139100906021021)) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (.fork (leaf 139100905971869) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 105015911243935) (leaf 140200551866543)))))) (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588483047582) (leaf 35738221944865))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55530505183301))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 125908377215173) (leaf 125907571875973)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 5302198343)))) (.fork (.fork (.fork (leaf 4899528711) (leaf 5839118407)) (.fork (leaf 6912925767) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))))) (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 6107553867)) (.fork (leaf 7181262859) (leaf 817072465783336024931681452042)))) (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))))) (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 51132727140427))) (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 53331750363153) (leaf 101553901283135817486237712)))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (.fork (leaf 51133264076869) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 117112149942421) (.fork (leaf 119311307415701) (leaf 121510330671253)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (leaf 122610110881991))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (.fork (leaf 103972048106303450790821912) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 123709622509721))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 123709622395033) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 9224371956933029675162)))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718605909)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949)))))) (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451415)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195679)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918370892693662))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 53332690018337))))) (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 141302345474265) (leaf 141302345474257)))) (.fork (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (leaf 8302034753247350751392))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134706081079461)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))))) (.fork (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 131407143297191)))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66527500738633))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 132506789404841)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 138004750229707) (leaf 131407411765419)))))) (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 131407411994799))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192107185)) (.fork (leaf 141303419363561) (leaf 141303419363537))) (.fork (.fork (leaf 141303419363505) (leaf 141303419347177)) (.fork (leaf 141303419347153) (.fork (leaf 141303419347121) (leaf 141303419117745)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419)))))) (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083)))) (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863)))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (.fork (leaf 2039929) (leaf 113643749955258445950943288)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956299993) (leaf 141303956299961)) (.fork (leaf 141303956185273) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))))) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 68727732019293)))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 141304224719069) (.fork (leaf 141304224653533) (leaf 141304224653501)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 141304358985967) (leaf 141304358985919)) (.fork (leaf 141304358953199) (leaf 141304358953151))) (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401)))))) (.fork (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 141304359002361)) (.fork (leaf 141304359002353) (leaf 141304359002337))) (.fork (.fork (leaf 141304358969585) (leaf 141304358904033)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224686305)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3424517))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3178773) (leaf 3326231)))) (.fork (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3359007) (.fork (leaf 3440927) (leaf 3490079)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522847) (leaf 3326241)) (.fork (leaf 3359011) (leaf 3211559))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3391789) (leaf 3457325)))) (.fork (.fork (.fork (leaf 3457327) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3522871) (.fork (leaf 3350935) (leaf 3375425)))))) (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3457353) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3211601) (leaf 3391829)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227993) (leaf 3211615)) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3178857))) (.fork (.fork (leaf 3309929) (leaf 3457387)) (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (leaf 1105931))) (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))))) (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12885426183) (leaf 12886007872)))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12885426187)))))) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 647179)) (.fork (leaf 1138767) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 95667175669776))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 13892714512) (leaf 116557896908816)))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 105563317338136)))))) (.fork (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 105563719991326))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 13892960302) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 105565330604086) (.fork (leaf 12214460470) (leaf 13893025846)))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 131953610063926))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 12885549120)))) (.fork (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (leaf 125357211287616))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 14227767375)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)),(m.upC 7 1 [6, 5, 3] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 23] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [8, 26, 42] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),⟨(m.upC 13 1 [15, 9, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩,⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 57] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [30, 24, 20] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 60] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩,⟨(m.upC 36 0 [52, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 0 [45, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 3 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 31 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46181904453645,327691245096974,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,59379802542104,332092513292313,340888606314522,464033908625436,340889143185437,464034445496350,464035519238175,376077273894944,376077810765857,393671070552098,499224186818595,21208797220,19596021797,23356477478,27651706919,23354118184,27649085481,55572729899,57720213548,62015180845,53959954478,57720410159,62015377456,62015639601,57718050866,62013018163,178140481753141,230917039886390,230921334984759,230917037920312,459649822396473,477242008440890,442056560644156,512430675628093,477242006474814,24430219327,28722958400,398961164933269543421546562,55572860995,58794086468,63089053765,55033827398,58794152007,63089119304,63089512521,63086891082,34536232497912903700556,178141555494989,204530908565582,204529834561615,239718501879888,204529832726609,459650896138322,486039175204947,521223547293780,450852653797461,521227842523222,486039173369943,521223545458776,21745864794,25503961180,29798928478,21206896736,56109797474,59867893860,64162861158,55570829416,32174977212080062009449,208931102888042,195736424386667,208930563919980,490440443531373,477245765029999,543218612277360,490439904563313,208932176760946,204533591281779,552014168559732,486042931925109,490440980271222,34536448719079703908471,244119770468472,230925091967097,244119231500410,525629111111803,512434432610429,525628574109822,543222907768959,525628572143744,244120844341377,525630184984706,552018464051331,521231599505540,525629647851653,552019000922246,525629646016647,516831405510792,552017925083273,31947657354,33021399179,31410196620,31409672333,31408623758,33021464719,31947067536,31946543249,31945494674,33020809363,33020285076,33019236501,26576785559,22281818264,66311590041,67385331866,65774129307,65773605020,65772556445,67385397406,66311000223,66310475936,66309427361,67384742050,67384217763,67383169188,60941766821,60940718246,56645750951,302267762492004626020765864,274910391472297,266113224183978,266113223659691,274909317206188,274909316681901,257312835670190,556419732115631,547622564827312,547622564303025,547622563254450,556418657849523,556418657325236,556418656276661,538822176313526,538822175264951,538817880297656,279308438048953,266113760596154,266113759547579,279307900653756,279307900129469,279307899080894,261711418069183,261707123101888,560817778692289,547623101763778,547623101239491,560817240772805,279309511921862,274910928015559,274910927491272,279308974526665,279308974002378,560818852565195,556420268658892,556420268134605,556420267086030,560818315169999,560818314645712,560818313597137,552017925607634,552013630640339,218839483159155665702949078,4107749085576597720,25962752060549764190518612958613722,2317670402008590994683928187101,3723878398533908715133967536351,33946116849130403926242,35421892403824187412709,2416744296976998144255940923623,2416744297419774144179768430824,295012731564574974149791978,2416686261896018120986900336875,2505885644570463920013420826860,162181069680248262223061613017412342002,305884946454854524398768372,2476109802223759500190707257589,275661800586142430563799286,295005647204103767823323385,251482546378130106297258240,25962752021863695240977312612389121,311907879299243541086212355,23909610725211147211012,2416152838,4026765576,6174249225,10469216522,36780085516,38390698254,40538181904,44833149202,3490025748,4026896662,7248122136,11543089434,37853958428,38390829342,41612054816,45907022114,120959970414883,120959969890596,411265941475621,398071264547110,398071264022823,411265404080424,411265403556137,31289353326164871090474,33650536567599693697323,394124871286943072905269548,33945864629959086248237,191337842970926,200133935993135,186939257491760,481643276636466,468448598135091,481643813507380,472846644646197,481642737668406,226526510551351,235322603573560,222127925072185,508035851194682,516831944216891,503637265715516,25962752060549764190503219527389502,2525699939344351588937154498879,2525699939344351588937154597184,26714110299565811962179,2476177510334501902959153615172,37635807919851809476934,257527913381994995692802378,2079954478262363281442927645009,2079965361398734984301899256146,276870726549865660946780502,168165922263658681007827977101796643218,310730390442951855835976084,110876397974,20203726429766389912307142815322524,295012141304800008190693789,114094936478,4209126706414113260082641113503,473913975381508598435877280,494455678061052546466845090,2525699944067294602927847412132,115708039589,3723878398829110705291095970214,2367220645020199975997378335143,295012731600610359648588201,2060145022143449308805405741482,2476152119350389026202514690475,2476152119350389026210031047084,2139382855178826834701491671469,2436553755900015486631912182190,116243075503,4288379048182891887777912197552,3733781910583041524623104545201,301056917940763964056211891,2060145021258005580073207730612,36750364204313750999478,461828554846805749273661880,295010370147117758516138426,2387033736919700929549111398843,19797493857452180284986300823704000,33650536567599694778817,3268312835528038054057002471875,291386101679666085457367493,102823137735,116242747849,2416750342639168027681126224330,102286266827,113023685068,110874038733,101210362318,30550979072081988686289,102284431826,3773395991840173693419877044691,696981374102783336584288512231770890441172,30551231273664879989207,113021522392,110337495513,478750269027835068952154586,304681923214942141158134236,3723878398533872666537954611677,102285480415,3819501137640591841,3070237586602510439716137669090,101211738596,3773396000105323967912179667429,696981373615926277934134157719443315626470,267200943162201960253231592,2198811231504886504404969624042,27747218134252147839468,3080149578105511013968670101997,3783299521305122794240196153838,3783298312084155274431668621808,105505985009,3367337156862788469287586763250,1938474340153056681989179226570437772317171,470277161668759962972721652,67797605706495997883648211980384342520,3070244840157428127491185906169,102283776506,3773371812585659403319760785915,3723877189608053071708579172861,102823268862,3793203041324257920264383107583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1184107882259596684718091272904939910680233746334835686487563152488651023633773061378501073802618263384943616903853453711904541750401884528865607448044142866116617039243581644629368098681825572136095662790121271511343843819252643620638157964367676272630939254259167453796379889468789007850125276839394838625178518785265086169298620894156994780896432316185093414639812769185092394065303612852591018239339720115009767406294142614684239865075943406517811055705422971048836332496280257021081365593113502011607901097320937541289431040944879482661871395194005336751766044917368979183814385707556166482101339087443569796912806285664569833442590696981580520389041211689027519169952653949356794415860826031471913975300780491270278701960505424747464730095106057235491366152801920688038175138242194273978472602552187045923304024567559964748146298172187018108985385026465481620120571702699260453197020397343511767670728297662022260887979823975252749196907333993351823024175296006980890732358579960607256409279280253033077381986649687734673529805519520135390275260954973574908243409402464017277792003105598924190124944295648226269712155102935030306761749089053461596469160274532454604955173646148222914892612292140935613304462925644652649804096483032479265218575063781699853153572814280028269267278445001941688400001327405465283698498706885598551084354662062009140733535849767362305825742196845002112134449086273906452364228532665574246484420711491667773831967959014482448844132536895945727733496123629431778241518939378501294964510149672559982403466797585555612354417250595466277270771985171584864496664793014723731834504048090765300246577127407203488463620881267272036629656582186664231288290818561753231311513904187181114981957928752391293428455796197050167025782919715731437983023430524501375252278635523759116544332949137604837901498627952701748565188302298410094919507817484085099968401982596801365948714010860135384334207901107408436273306427576802273548725078884064107183838690748245853669583165617191850317560887934372987432247655887549706193460872387842244890984637587071841121225247232248640389256484370703221837937331683948343499693712632561113193517763780541200513183161921703353552521316219020851092689684131749162918062544193559979684012154038707564713941071739527072720519982482544620426312356989830175066211619071507618433679364511092488410355004657833978591605842052871946925870198721389894349486575243383363779972321265435464138837090788194375671358385226936351603174570663131226415326209197022989437922592573410582817177367981523635762410362258536853870249564554233245040794234440388396757797225924718641290641158562533428946466293759264906463889445065840082912715012529206058849965354053944716746386191335668974774971878543679459763160841895508850785473523144551920834446400848157190795431846959145698481855074789946395631914628914996201747034310440826428902570404191373725032367450663845035781733262621734059787434277728442908808461723350811796658206642187439579041160114626805335104357312068883111234949095081694575844811070317730119954640226697441848589649050050502259246394979549875573645130939600387653616711186410653411998419041621127273535744976448054369191254488708808342956785567111468263646143195193908190313585688970775538690507762400078677961508288605962631275806541673626427758806073549280485611362785638180727227890612666463827689771310932932244063107894891732484389826340630912930468465104456855440708316511533713136072566657346612484456200650000745259103226777251324593358781138804188558599487096348406257189316402508497695248774037786449584184433137208079762556197219320619947833948255800023435334250334602893800894172049798846492276021314395126006515998493237080273675789186691871006566468304227372752540280147283511319342270687966941277673217818249147337145471486042439705172817860065495617363131148300599441837289941905265930784588905339443152247372453171391837682390038006865658545830492712700694493550090464757985276845007129737937141112667322893529328708828593379618912662195614602330842192003980659104423628651160825474187880804104501789202241324539069535001446648862421605807610675007220969603107330241730430587214067879653923565609160066100348701376514)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [461828407236833154376339968,3763492480381354750471275680259,10304702164991478401066422056653316,111948763653,37192869928888724754951,10304702166201142054406405964435979,111950074380,3783299521305122734857978089999,114095002128,3723878399419406515654096589330,2357267556681259363553881133587,1881880445346907620353327534612,32616672055589132177943,101211345432,3179184781543543384335481311771,1733320387077744279796490441245,696981374102783336584288512231770889916959,302266581756288516842918432,37193104116044647141925,16815420743458435572145318164672261282710884909,2476152119350389026202514788910,3070237586602492414317411734065,308312391481982579375968821,86177976892,70456386216624323759461067773664432704,115170382401,461828554846790351815905864,3783298311641415349487571767881,479948568225676996370371147,3733781910583041524623105069647,101210690128,479958604479581744309408338,400169500385016218778800723,70457359891139638563532955323616924246,115168023127,30506011840789780536677421982454361,696982703574227489305465605738508566008410,455783925748717205942375004,37635771961429442105950,4594210436187886176,2545513032866859723422497837666,691534197451419366315262964140858274222693,195868859424670205243167334,168164137183839846872952371244856054383,227305210955793596409877104,3723877189608053071699988222577,101209379442,31289407195608567812723,276871759909884336914338421,295012141268698634814329462,10884026937242761637922524110022767670521369208,3723878398533908688737902826106,3763492480676610742045980365435,3080101211478870072072065389180,2050258427823658535146222457476,3783299521305122734856098255494,3783299521305122741453168022151,2050247543801734959974629413513,3733773447659456241663342318218,2416724952245134753316167357067,30506011840789780536677421714018957,4169528341487910098427834045070,3367345621852282965716307153551,287752387290192786956194449,295011403236850093464883858,25962752021863695313052498836361875,250275982030031238493868698,102821302939,3793203032468739777818262508188,696982703330828645146361929322973008728735,36749283285420354081444,3783299521305122770042350047922,2466271570988042082564615312051,31289353326164871647924,2337511298759113074572677255866,30551069137479882511050,1747775317240073441326516306448485392192220,213351479155282403686396023352931914567,1742383309311333127247461237798951189910362,2159226169780465677906051928923,22717170333585490824875045145940840,22717170344465971189690463112794985,2139417919635784194912359682937,769333009622903951818807238315100544415459950938461094,960896779108099568580604102068400090083635402235483067,14273604069880145037602898262180969816582525891,14273604069880144988055070446222393107166270408,3464767855461532438826805337865594804764334823708030635509147443303406,25962752096817538850997489246409712,422945294856144096536475260969921240815958840784671708436174902257,18580737444490503000995491151778807,2047303561842932378178419175258818193626111]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6417801883079514621074740246502375461197488373935652752450196814904107617672086157043944486252768582317629861275268687110147506857331373724420717469595294284723325944095224256615781438134961122845119145707615510238369829331679715422361409498792681115127105632294984108720194110998088693301539014678300440904505925731402893655282182304832345862348078399346188887666811822406470876637429415907440905166977607105859125697208727278182402791706780881710567865155729629255936829002053191638294846767105541459587398418917363620852048063632196512730145645426055038681061776119196523988918278187560741201807366173493696632837181240214763465357098732311742070863907289654034655019075898978630877772551389896649901409039780934480542070370567992245684981887884924865360211386832139138632738085800403156512377173376448835372201533466492499477215592371092299933693560368343223849273189811774150810895859382823451925259895955431551585857626353564563523526331392000016017071431484001702711329119558503349295753911009180248140413674755904234475484243732626417433463432868582491973731390638030433174689110592459914367990921261253122655706376133128270967209556471231400957153010837044719853789507615856881437195387006728046790781936437009121443234465450963257819932245312495102663031553419150221714557719865559328978739074614157082629081736289494510218619776315602033502572388387897925220763776904215083261234665993857641227259737507877299156079427383848862753010288654982267364033528634041024884670207127090693734465095135642624561475618505726248551010155767945666994460051868514192396065711433052101808441772496063835997694084798374302751898571212879109126235421029499141218699358732866495532656515461019795519627150616084933606432778033008838333440957419145522764510391525126894538817151409174131921587676691527829249809467515103117875314707269869914270719692357853005498898230736300845771717489001976990887166281323964191326215427348051839951851533704253634534805204855233906762213681398419884198029547529123920085030569325916717817189794909104171107593791613487873913711561939228027582174145689533518366320175095582705858692688922024422364952429015991545408574547525116685279307264260121758147445198710185360842447191682937634940203889308101534008985148791993880510112955051714037002376929368268501225045285784004978879520462971905597338267387753479295643579259990769132868036393540942762313514471657569173871736190655926783904363487407776990142103313542340001048258534678162189128612241957012050811709738626888195592945413000844259458950893178770068248064043763384192341659263057413012306404531807512735967896337889903844473644049161219230493348693148849443040755267493600039491001638724223838471559069435250941648073638255684242856560611653393166259491375249372568317534439808718506953952651412626103762746256478961156475718732069318352095202486873718320994673560545698097176053493020521305727480703632382942212082545308958167074133819684182457396084216454982910615448212564994839505541808704447007937744672585322852265963913482613896881538391608360428902833866003929548687898862629467698312550650187195190870666311006124001218)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111947453616,3179160593728676871368181159090,3723985993964926174641589589171,162184964378319173067663356096038966560,11463955188138841825126790831016996046642779425,374776154674522877107836195,127895220370994013727906730510039206600894300591400,257527913670278155382723883,295010370093037178250171692,2079965361398698948907810526509,93910713752495762572337023668617943849462127826223,113020540210,110873253171,305885979634672033417991476,769316567060439842474714162873065307044416373480920380,93910713752494432938683128649925429085375888266559,302259497341767517918795072,302259202175810550217938242,109799773507,461828554846790343225611588,30506011840789780320504639868671301,37339633152170875229511,93912587281885778268356443151805907727165007762835,11463710174865043083335343000564309164822009292,11463710174865043083335342852774084823831975389,93910713752494432938683128650221261557505111528956,19148902413385763214680613261284861,3733781910583041515824864040446,1792753599844916137768373130751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 510554656227984471843824421848405874695347053291486962144699631942816762200234917146464136901505937065157454193670415643569439235866099068356944039093635368059916996953529999014648997374727510613779131468269094064955975315815279773248457611402433871653455207812786593142622978345025327975465529790400186685394833502249521795441583916834265153349779755124740347891088398312306980033387349535791930238697327861190016674915854717155901153049347995562055834246272068490052027708819280495987599497927836342975973980056178296824263807343353026956443067303107051953157963956528414702934483988590725210028521951701441256809376815988912954961097302359247680873782929466398113252442730145980928591764240645605104414252337101647354904700661150350408502663820556844563678608903570527978487479047691509013883257573611752366051971209766449965313966108274586805700903553484672657331990099679053368591810793315030819364535626275953975072939654681138520687587425968349349613623362430772762615931145693542217114636723074871400268271623332751195730878469765570949518110338761840453377197876280569950531653792439070054957650266272013866103173586750191145150608059120545217100075335242520498322107906523394240309834365784155480570735366370577826526243343998346385974232057092652687162163788768056650128040155848399276537610065566563335826166542195558364316129392390380387239603186102198190804895827688886048709354969578109106280912403865702278320287151977618049364507381644533352245116572853745836740284580010055287349481548336783973599701441199673682748015387424170697277416197540839015263382557279226203715423323673725379559215610794960704573202486765523837579607346974208177610262507346626116342680344257929996214737864127104074197655905774454375415401046099391158157053301531042199748214378568164003353323360937280546652292079218826160086545204820910776047893900430959847981396144081327059426928598176442838004855041601990218026600344027332950721003176955518025760840802841342696932484046901452630785019898116404414749810623689397025675282176435545640704528766813298716519733287061560114402994716140592373540783281970174308271204978177169650690367376170734017449345948626046201838443840836576494296555624232876739860776035044299450472287148481311949480149579592745434605369015997459201562413145635494349192675104154176004831929396624261420530463572803582356988324001344199311294059255391138039429274938159934080444919974187566621473230567401635319221861341459956685235981851948198627380048648669435573890112624019205020659318121094057215711260775305346180106931090828423911546932736236417505284368623435893891244827584352725656142448622679171343811597413919717849813419130734638296616425894907176463833012104589143475833747186386344277816868553985557442861983626180105338216603873966596324873584383602728538956151871056529035153333412521974374515833336952124240325275479622627793815199760428287244586366620140532)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [116241765920,295005647150034184015812214,1399378683455205454508708844332774025762498,3080149569840360739476367480515,25962752021863695313052503131985604,96915920582,305893801864919384413312713,3819512132756870858,34831632655246777521868,111949289165,454574557099129818909021904,285340734711801393967175378,696981374102783355927101626065837685216980,83086648750900355681845256572353124054,374784271350003903954097880,2198811229143649199982066996954,287123632921345234632269049637967238877,301057360662648111433389790,3733733552221550857218802980575,30830530401702795198825277953578720,489630011036498777707058914,3723878399124258614864468776677,3783299521305122770042350180070,32470161148251430590184,84415795448678549124518348053125011178,454574999821002989960435436,3783299521304906568672933287663,26043881735241000870702729293338358,11330128950169420149906244120977724748571055865,30992789678531565930450872033056506,164841148185308651430645697692759463677,5709682307680071592390374242083761383137515262,116241962751,85080896432399606458927044153314350852,2476169046524950453928337250056,166172891318783489594643439000368781068,769333376202711416948055752218742452479000247067383565,23909826915584906827535,28337117550869238257425,35420667275173707650835,4576057476125529879,127895220419994674564521869248765150071068923041560,2545476756236518946122540259098,168166733312460863403999149590789297947,2505817944724565465595264997152,305885389230740095793469217,33649779844097590302499,35420667275173707650853,36601258895891119216423,26861378024972473800489,85080409377202842203191129046980007733,20284846164662158320711406885869368,51629138010985723608684598515958665434976485830501947595069270,696981374021574437365432458743059357407091,422944492196420292747229790161485080867178650036039894295666661301,696982703574217576106217593362919740905400,23909718829193849739194,51629088929219854308639142185421123836554346684308448416798657,37339633152170874214338,2476109802223759500190170060739,168166733302550088206506734522895603668,2505820363166608626787749042133,305885979580635431469422552,66504747810155961954767683172923370515286237091802,92816594428201334153142184659851687898732376856544,166172485690399667443894345174160054243,422945295689962364049736518854391067716048350898598219471971063800,544812009316528308464584769380649063852860079854262271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1910480346603554053375472088723222893786138013140289008075150270311932947306903901111845682771224244116528893867605102542184994209835783705875877993935743282446554967770177987164258583160101837912920125714851004424080940641298580862445470827541968661723226363307767378861188806890804966210533125608434749085650787189825123964105946174015240050755496323537651915815876442849539125619889327450355672262640760013885497362961844656700172415771194670970337113578600251268485157318768089392175453137633569963280320250857284226521787569410476651323079486964266121308832438909996046589837864470009020822193029550124270086478641791334295656982396834324858117110251785522368869535025969588012386776084779266324857666385417431604474387652826858419950671929988768480445683946978997483263118226465952420140875636508762246540271288309161117203304558965030047742067573851823572927486770841676175058563788127551723145788931276723222958507702565772329612949170817272357419119246669731204893891600071910010953948393234095544142659740635822571170561248471913886151306849667050562103635232944887905761210322857048242074400903417112813727337654151783225936339356591917962745749653232287409316176767411236010811860757702707958764725699523883285395648061440922142649880539831696048325125320500284068782186437741825039642579415340572012904542182871570785501012181618327078064092340759331560031780256537195924295827781928285065583544100355256558721648409526997390454210066481663797395541568590323200377500434339207659009637271451915108592332425695651734181497231126502565604399367748281315107811064217234278999249078028513874260168433119038271227545055343115096875850298871706493908766590945138656140933902010676936331051948064765977660940347405798476780428180054982930204617413606626065755206119435977998740306266208535313351846211282801855442680065702502876304482381107969203668103985504857598966504334228448616333349657741326776795433426450733983369832206410485874507354987769862134930366888888041186520755420550637988609015805697667898781480241358568069096259133613252509025561246815991662470780239447692786298926018356178425127382382548186500858121431916193614143585656429556309473882903786326233189935254394760810075777935595180452994308641535965015211765937474781847381984134179621333321905434257273513894588393618870484152030534815260760173491377194628678447484519959767367578165342669374390081091446204403582042192466244545252894307494598322189277887796994099931173239722199337475782328925620301294578001132474518561556510047193274194750812961494237880638104978410794587338171009535601227079655549312117335978716405441725099447345966229702304786227614971588731727166757826864471409225084857183526697462996436000916780024597381255156702381072317752096389860407727525726521552231658795057722249783061560096177620748206514934927388190870046463106483909698041748623244426907337950600573286108327444832900771008667038034983483440149066327845172771512598738182264527244655202697674360930630780193608573795773217854872574615446035637233516708570609437053469495070184646251493083057)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37487062721259958671371,5709671415984169883428720455251302520730720268,11463808173528260312116496882930177430578731045,20284846158615905638880020959696936,220050178208687569570338857,92816594787550148581474041754013392623481943726122,51628966335563993475870487062744710556461875346354923864299592,748378731325115825913916559541245886571059761807726688,51628966329560508296468821468304369782945549776482696514935159,33059484033738884520313,257528946796050265823353216,3773371812585659403318149388673,1361288325845743537990507529104133618473346,3793203041324257920268679125379,4540129834176256389,23909772878986988362118,32321614270791040506248,11285505691678848606429642934054897347740473743,422945295689962350896221782876264803882884856452087104365978360213,295010370092931624862914970,232516856212378981362123224558344851150101800022395979054763747872879777585594,4716002117452850163985868839698911384664480271515750870301814347944154373707628286263860090594520658112289279]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 21503070647272916056153129839859823237818557583914159519458201558968230498527524117246390687084503788156986179835903682133864327344681533001060940625372652896375052409379573741066051895561113616380847395982655757716299028462297118643421164223558392590958649206441110405680284915334801897658760722588324463349284965346564246237139626267899331786282188405147207796261817853739150329713470677794487463807785100065729516912359948258652967642319524604718929124545367500866390310890867102707623439211181212118890694361088201228961859647817940586053383133956536787930488698780051655721466954886772440569658874464332051396588003876421101113265377290083114957169274258433372822303837862954948167247529914664688021873718018730039767752365369861922552134557523083916501741729864366073947780938255691813293347236250342995833141972520999061975503338623072672263960078916641815410864453016208252593377330699374399845838534466242466775077231861021218022911691952705468419687595033393643213729555903060543758102439677620882827584348053711857007746617561519404351614225409198462566393691394429753416835894048418044339260174018574926720459452880090908368154379925664866631186560346790721948290215672404188984218123427117035624048866724584274604473879808595135531567617824489781737594857371131300762097745523748528563949667445412813716744156335466915849634520788078604792764620386007896750599740552435411144683212100176326120308952653024915774827131077077369530886417449321510676044454475658606779284460904324510362785121250732105392751386278483101581993730967544966059952762139052310278000252401067663284742808694347301429080878529447932866330204455401171666277881605062795830133539892185006463679007434061977275436558680026310951632918088584941370570347910527004231336203185403238794015212782061433011035753810623739210183046724078144527973591797905422058766749578962837719034962230224005314608195191994945329692449685876186502659560856338659471607306450457419903186268160838037317921290409293259376998238536238891838276924438571150720116042478804706578944347156289186526406988175217202620489681828291835213428429800864273294920724625955828083792489663021540314632758895144141755000050291958531665103829732129482491207801751959083171794805496280375332773368016926388085863823133758251739279690124076781765689959128880742824695310627175690795116402403741950576283360855159239515728324037018086496097007707396302744033846842149565487465990610810989953308019338202519084914947561334791898344927339551971803873753667730420066572727648536811447106405587540302386630289955057077790250781880455873855245014345536430667042797255956168980789763735897514939850175390188168509649339757862268193779720165927489760464232889857496848422266853756877747242403026039494600575994021226029952758996024332104489114038626264404331242876532425114734694056199359236532517859766819522598536397412038050319613889628615194983518176764898919334628)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [85080734133492973311210014730942716458,256314707179050564649097771,83086648750900355681845256565642009326,696970071039894946381681397786508253993720,696982703574187872805471228394173193689856,3724005336778040008708384889695,37191554706249825000325,34240472037204135484295,102822353801,307094019379952799304162187,3773395996563116707419159272332,3763492480676610709047746141069,301058836672403184003357582,25962752021863695313034906650319788,37486702611429177891758,470287197922664710911761328,769328259073533041857037819388528008083397832126766030,459410703171527897864084432,2505892906980809658449489992659,276872350151616307126082517,680637185043761743939122031412482794527702,33060384698677232180184,30507259758095331026126583596063705,2416724952245188739340851321819,2416724951802412891149093477340,5709671416650001142840272022768066078206073821,374785156793719442012576735,769326433356217692002411848924582027516687872242916320,6302382007354300410763902662123741165756873371979764636641,6302382013201020692849480467196942234773505804512727047138,6302382013201020692824224729579317948624672497669500214243,6302382012835422254261442210856919721606900383507291741156,769331915280779126331648314890114717416732120078261221,769334107533235122686025620417363791841261603977075686,769324971676152621439765720045801909077596895003974631,6302340103178730383810011678954950919031906576147819174888,6302367044866180435254934189827043453249642604818400189417,6302379018948604351165458727089852580935798600128004889582,769328991653159822217144749773264969128603402125089777,1687964714027935174759746394394301533068277,6302367043769518983927474395483867556059893060492015868919,3763492480381408751883483225081,33945288098829181197306,34535439789602838223867,31584104822205959609340,31584104809011551476733,30108185121534821669886,31584104822205691010047]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1462049756389557150007478027933295554188932522612038076135801104329547043561233414360104100625186434145647457112677889774869186384313066880666388069468881672251221803631734055847356612165811877834015136604466641763094234058974476471925694461065637498284126132719029004016252030396059026998841153996029080411643198383770349928250188228142896120900108382115224701296646085653784656217820473174709872452622097730176077449785028826819681995963931293988144360590248492420899588386706513753914838654150007977626138164190064355290716399301186340123437161814649623703671041727268434029991783131635614352409161439815432127780425639345174852251062585168998737579461350584511247110342749759352745548066412094233730418692488292298698691161616872550299181019052605628842846081364113882002992125775281098818425677857120324156574353595407769194533029222245617814703071823813340150070470492793985212424580226438884305275884442615277302838689861956954147281389342031715084037065819544917415478936653513008026989210393600480601483484473616031084015960293594446807250221417187350260185019099539359842759887222634824707646000192412568263320457054405619789449446378775269393626930578043676716210474200900223302296633761084069934804055040216593632427618756552659051557467325972789060991651790858983590925049988182825354274346529301193188713570708529269285182775830350267189336629457670954090443957628946979840136778470976538579759191657352893664774714017086762320559937370908300699368976241907332808153932740367251218395726839085384595069769187522040888900755640913389880557019489520323658056915359718157032779150052569813971099833186396670478041328436046150972651851556844787158297130847683752135668992143958702708873906250645995996005615870903494644873918271061823907382792435393106474828997403641219903597289830774881904741589585572482667112622149946324980272733176515673314936076488912222946165567344379506075009207341080908435079547698930829790393620631550679281929715852782567439326363186163269410988350786393086867011785245014808578203822036015671402166846273359577696735899385239014622563479157214364409570907707221252472605211513742799828818981127937901030451685581620791486210919746633456617767655391105341584574550704238002416504540280231491134436137164517913381853582424264875583415080965790555823307894970765783112195732374445050464573638486779426808822395477931387201668569525721972300082419704080876581906212646940571910408381560389281550958406208206226583418060499313308873589110226205749571838598220316467075217401908029352192144191764373527197456680179982822165623421068196335700403300151316534769118477330749291570610107235088281362705046870829521033752160299886153986332005329522668858760507366209047787835141509678009505229974400662068528202915310291070971026053482496227212795117251623948765886877132693488358493019534815957191783087036905993163342774419647314534280988487797559417131745320062401661191707800525288850744721415859526873861659811324073289446303393794841731236121119636262622226005907029209358078947324068680)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [31436639013189729229824,285340291935891636538874882,406215605132538870822870019,340930363831955191593769988,442483380261475680100228101,336094069753274360757033990,319167042423459685991586823,355439244338615427194231816,423138205676134613663030281,51628990873447925026558578956737945209591935844998199104674827,308308554216915279507528716,272040779628476411782601741,308303831273901288814713870,253902021312832249476520975,305885389230775280165755920,282918750245189330402221073,253902021276796855387790354,1257898213499540007081870236691,1257898213499503969488221248532,2773092083064675681564833225749,3723878398533872686328894495766,3783298311641415378067088448535,35049271596843900279592537636477976,236630168396478300677392952305434893337,493256788495342665231178778,493257378863210619048631323,4090272371908672979719595072541,4209121874843481996410426235935,4209143638755366494641562393633,115168222242,4169464264581917168233097632804,475112864947218479671548966,475123491568991181428038696,106580188201,484794898125908214825688107,489619974782594029768023085,109799578670,109799250991,769326433356217692002411848924582027516725255638260784,769326433356217692002411848924582027516707663452216369,769326433356217692002411848924582027516676877126638642,769326433356217692002411848924582027624816044741663795,769326433356217692002411848924582027516630679651982388,769326433356217692002411848924582027516694469312683061,769326433356217692002411848924582027516698867359194166,769326433356217692002411848924582322880807615151381559,769326433356217692002411848924582027516630679651851320,769326433356217692002411848924582027516681275173149753,769326433356217692002411848924582027516630688779902010,769326433356217692002411848924582027516630682069015611,6302382011007831442193995944051383736224899165853391952958,6302322142054135332883757866390175969416815135804969458751,6302364052075711920058937057172159318539153620560164330560,6302376024697124934815642981758308930329650650755649412161,769326433356217692002411848924582027516630684753370178,6302322142054135332883757866390175969416959250993045576771,30255578934535570725956,34682797512225863113797,93910044702912564515125380154966617099073253448776,93910044702912564515075849255063377987386067033163,93910044702912564515125380154818808959302953770062,32470161148247404026960,37339633152164432026706,51629015375420936121376411383009720051327746846567036569951318,2505892906980683546669371759703,295011403236843491831716953,2416677798529620899475105160283,19797969280834683930549271726267485,290167876593017188353743966,696978715321966171322933316035967319841887,6302196418201679695936775079807567713141995953128469863562,1901671767873296916964481670283,1901695948751124676768366894220,3464771155109312343789985072657672014818521468253106723576695257210005,170825595388028443832807280296320998560,305893801810869576514280611,291385954105665107338075300,2228556856904981247975163075807,149555919016413627872089975658121403620,295012731618624756815863023,2416750342639167902335458450672,3733767407458171298334319975668,3723878398533530386369204690223,26861197825993812516145,28337477852030614412596,35569448322215824235845,232516966667288711634101359152782433287719756681223944310606457087570042330470,6302256283135844829285088825444599791141718361939878780264,1047163324440119483613221790676223761162345447661891247469924716040578856883280777471759654258,2268124992487119618989626269046,30587141450182345155275974572285354,302264220284781501363101111,295005647150023189973278137,30506962616218127946426125511302587,3819512132756708797,2416739461273719756116578147774,422944492147350503885988809802253164523092415295245997955792412099,1047162826570418516849350686401271384754307330123538613110127122866519227332455180012526935509,2476144861072528324441068772823,162184964378319168934655794120283397595,232515751838592170437984454298672772319347682898359437497525114877914769694180,316485544595417188015705071160621575990280259678418013641067680520666390558013347986909864352207760732906848323771899,1792733046039857280826529816060,1047162824809578367522197482841029205281342019120583064681901235257602566975780236067603258879]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 45514245555978200462795765237079259769591811897527632608455301656003391886956007945764082691037018828975964730219773832872885474304305623612232573634250323585523868357509027767945580569834583370690251340270195490625981980912070614114351725789076739104844081229595007987730169559646230928162278913793768655909235828401263413004244118353242260588046294227197042722085060696381981549669964915991116432647615370206613679065206467166115671544081857538353769680493944928273226985710246377289063655806653848082038685290246359615938238319615430612917315875243948851865560724023367662903874919548903511040944938022821176415365385861296029233949624434377091557573992887300465653043353447830715545581173034654145323912288654226003632689864102062835074408746787204626986607816103498962313055401234885005936502040358213279591818797480270534832017777879106570170246410627632759806098670053202744906729987582746499539514181949014793281302420582810221596095482094651828899999810361485025963528460659005632534689019177665592314025736893804924394455545836074145542995029858641931637652526346033302141482479528204753059089895499920993326738169880891255715098601137717605532881270743255271415648117002804225256361068736755713121388036160293889569920264892081318064593141161633654499048030774997249143858252023289879597247954180675211875611176961854033118534729093323040963248514146192714232429226377638776728504818246583344212041387341060203568095839946760341152435351065223373086054058019913526871760193199138717207994116738683784633990912817456824140616878045936017303318472719848618366437092175823122089872421333452960837009623579817348885213957955319885814548472650484574487165295234687856018138462633672198134241854525171735410248232844834798804540438309963076315700295887510185427970054422064717202972793838187111316681418726312149397593791483618792286180107214970732259169397593120322937035081579886863077553889587568017056590775737373780657791534937964537404188526205115167142458957862686330499416884531488837466189360900613936062652548695306544393081128912493922479809755130819904891154850548914326844743116161124415654706257542135965066645209722339803169520120419950744065919947569707690117263736299003986882252126538281243221351047302150198200873124358209164725219667977303600579297559751179756254766282751319631165772417993854055506194521063663404548571518631029491540438314076087367486477159178854588532193258561647641877807303518955132778754777776191396771752704457836399678238672523859441392542202998217055623134673502147432079613025026648629085661086598992840592899130975417421524427370602876835885369795498039271479474684162638511278499854593142224982845903818698524597330254301577535338192537669760834973320519715997621566755710196990583113818501914613607715229038095918475731765221488561785013901858150013439271401264925616681255853162738114837732434804676760809463439270966978653726830615106765473668734281809668614542108325849643759151419666255792715123365072735513254119980199473671460539926430279150939442752495572224808655880870067735810021335150522975099093548403563301386442766347707797709138372970008039969502689584337479298319674345612425553576709916096015638869702598562275656472980708796218631682)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6302343101084856064850496741798490724041014594277305916968,37488252071820866035252,769326432731731488905629933204205332432003992194031157,26043881732822558899625518589288018,34240327906621554663040,3464723429851493608230566901813411749102524664112808521584819767254875,1742414542274605278140960888175974121742175,388083340809480362934345569,3464738235776898890520925195092076311546514025341986050973898161790834,25680461966938727686004,70273941125636870630131464696450166479702181608279963106047190945999990136639550670205070177797054347,270825064199759061132025741,85080734133505068915752721102109679508,249913038346299138246847887147439759258,295011698492852656843923452,51628966326580872056395118384064106997447804601463859246964735]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1085910020822401421243944590078816358499392102249379853586683040559670390755896747251789517915798441396184516183217586990210666535536387987900538485692887750647357414128245489375507518647728937706238951976468825292514231917575047144975536640305120654614191885659785575455903040967879554416991818569028076771749241113525920840712839917485985712227398140607275990547317150346756574588431472022534653983991110409060856224512632156667673453544281958136291663332770851586510172871459323521723456921414230480503863489588815298334959120273945642949294403088498285795297204422696645276913283942154309997672652809473485274615423323876090853549307820960708093675205599447601430851444694999794842457605860236480228188314072383406880705778700665826757327543391580804368972344575896585323346356677675099205838141719669965281296522184354053633903239702453720705391329019434127895883773858471276999337973398288902762085873392565298868069030485099974422213655681373723095858830888423459019527951226999272952454382502633642488222933457873350896148210253812067862700839439388513358483670713961727406522532508184105901614669200429988323468524098953753447820470916974755935414631528298111165277283385412549176433695751159983196973947782688763982304640290444444576187097582796901104249866655355226157600249963699376919444153999395624045007531943346115408825807609183138152247675621725048408613290273554836539400979634265875506897298635380784162080437218650437012738222900367102962113353655819596764675990595070936867830187996630695921321817167786465895854080969981637080148626285217103777589944764239760676635294513235373667447411090827523592662471100264348886598973312639609691345952251430219497428387962927339549214609002147489807917504720987157104725578639441089679758534940345810113698134796031450654727919733293575953684439428081277392482299092892509655036875263615267790152484692882989619431592585098000688413391781303207618296908798729885639362175789226124383980603267837293047952763575007391110397598885110437035004791580392543443501192415412720848699192867248293564143512938394344354879081990696397130791141793707501785592773716828819411076677993612363571356445788378978268248609096420115335396868597206896540259090815014782256780455545026807828453327683370432135321453326584233166839463297508874312446278495696781324497651686356711606002826548226133791283064376269878327481419179050058654501640130398601451873037334831992920235125194980667466338420737841843328803902411577849863428343139573108161768119392268960950211384757443608963116312616015932878999153631524914565860618317873028927731829867989200316983259118463555837556743273712224620523736421367611727414430752931406479092944395273680063187642282893653418179671817211748415975792800770939533989569282906851658000621422842992306845639204219894370482724142929997129074234818916562613550632450325299316519234774211957544548558688443265371624816875532187830270710842409636)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [34683139858365310705665,2416739461273719753907621896200,27156778182317086842890,30507259808878185001849201125793805,473915451030958104606416910,2179039251643550627919248629787,162184639830051325739460439622682812444,2129510768264001333967905726493,2476109802223759500195002425382,18256337770557713761610021663285292,3723878398533314149815147077677,264782796933714012697239621,308303831273901288814616649,34978161647371867463754,2456291877425353621063954342048,220045750990096677353300169,411048357058066173695500491,290175256731989884867223758,28383337892912577353945211136144545368596412370021981094620935468984213714,769327895348406079735079293965824700253237866873135319,696981374102783355927101626065837685743832,166172485670591416561234960056685764827,2228558066273847025726294827228,3763624253738558737806075502813,227301668748563888372359390,2387020430027524740010880540897,2416745504574418062178744148194,2387020430027524740010880671971,2971262829455368706821523382500,3921925832277013384419533463782,19148892559436573398894741836931303,769326068471479198823063357271313790381377198212161769,295012731672674566862414060,2337507670653596706381431480558,295010370201160965587345647,303472260534549017392718065,422938465295896209866241542429828539299136161580666027869279265010,6302196418201679695933451441880925961598317084459442544885,36455018197933184131319,769326432731731488905629933204205332432003992194031864,34831632655242214121722,769320586725182165293957118472129793321221399789347067,35126023839124121133310,5149876400598238099986407676095531736466184503417579566623250226422020,2357267556533577324573147832581,25962752021863400093072131648692486,2179001774795568621825156587783,25962752060549764262578405214036233,34481294777909059709349235788095755,3783299521305176813237878628620,28042438110221288939790,27156489905753658499345,227305653569578170133061906,25680714168521618858260,168822178809387606603971444087015481626,31879811277092125319452,67797605706495997293460516603259199774,3783299521305176784648696471839,2268172147088005049414071230755,461828554846816746537984293,290175845820747581702447398,307098446706524521676906792,307090477604956506113712426,25962752021863400093087530717978923,10304702164990592849198520632844593,167500902667128020416826783050263830836,102820192565,273244834714925284021346614,301057360770741099560050999,168167626213903181131345639724951937338,2080011867345974132072969990744461946954044,3070244848864273304883368337725,6302310171990930002831293844862154743555064434185697927486,74445774203715787254945616538280206655,93912096600147226530161046626687495403728899842368,769333011585434864168564892847686656785037397008490818,2387033729982806295956517429572,162184639830034395465161396604795724103,276870726549892051369926985,374785156793719442013102411,83086648750881012868731422505289916750,257528946742000473762341200,274454203490631046900326738,3763492480676610709049088319827,93912676283409441557987341170012705224439379698005,51627887312019975606151814995195381299140243379566172651823446,218839483177187659347861848,3723877189608053051911195861338,10142413177601617588666006243123550,20122012411110607173934224311492961,25962752096817538851015077942567267,3466348180898894686956422930789,270826097397773511752163687,19797493857452180447155474391048555,1852177139877617667393531322740,1125517033775684188750613391812372726764826106988863920,291377836529406975846162866,51628794675094154550648239451356154427832709337926200500593075,769311086206259728507826004411410733391981000130994621,8578361949334271102207279781028037529040370016003854236617830947043976720132982380234862859985388,28383418678948774253491660323356668287579725957281068249307836028038849023]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8726849062696376312121326355964564022010133911577009841736247412632311324309658855910026653583102778294869950648834491090349968778265032959040223588693329175850504327235941213922572756123995739792635615986319644275324312261217730220739613676712427191897924683039164595698036456494976041934208572375071957658428819328113886771007915903254045495447335282806150141660389702232685943021291795867921508881467360689900402116041306898911240808096745428167719419436606883363074601474873079605784160942635035920136832790564682455019929485373494538200276091151154900817077861507823615030849149647621297791781589715391628495459842939777834755449591207944932267625284431744801693117938976912617889614524557984944870179249623923617482509119233619296862396844489704996181050568966705693071030410333042739656746169748795815091506518474228444637120485135812417630791298225017061453987249661856370424657271307011217255734531370766947608014044495981715946360576083513810267831800992445571214321106077420045689964552308685584707468678642655143191432108961661018978582322178650171761406094552625871019684225210696881885451017781539681448456017551348189538839031912502648192440596531102862896654562622198495762296189544208912753392803787118684005257876958756303008427004801881707587997210780191671008333039420941287850732459475320169934187789883019850645940455810233024886809704438752892142539996839753055061599984719509767608912968306634137036932484079740084643874743594602435201636920937615092310035117592426854635602451560295116779620936601679034377770439213673246487981245416396109171298476319031552787967130694923216832440210572955956825414833200744663409105131486515602046181921000867289475048919475884178779204442330169251871790765908644325365186975528778918686547918506265336412416770409302537021356912578690122319288082637182772120783736646849117583971675254412586194143324700476061612997740761590750958307537781556355013814993133530802253430332043968501971280646548370718767210002222394249068877868884170366167754823972106538297089527851798036178695141608202859188634095110567714836034544732080661065457739005704988655844112068869830477923227726544343059599767113621249279226160684690454753532687674573357983795593333562235056733386031932865350304940373869715072886177149894797098811818430845865054498531313290110101722817003541960760179546556708455966773915185086786359333666356579231777085511349355879345237987190519529958524414009246958040369712554260557832771897329094377337082102126217986281494327876062616767732406307699566669822435128624015299818463998170394861098678250245326205718191488997860403924233907788200465593437902827065399481140073801884718821192371697062456413448628810812876905668244282706266365487607390133309229733934541888285357387884086857525395803201260286279176227159519983649003891519728676773671946014998635101135281776757274578732831104569654075060489181509410689131785264696353005090134895468620654502183977564805357166075852493851475062396011435996118254652473351760211584889429981595305791331648686293948205990851354327797326477953141163662547818680876467698023239356754816135900345248857553893221269610919145683144808181136389310443093240498972244584953231057035444469468501029283299001661519778452536020287296291662565844494920347926)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28558900518836120726619945607930502,25962752060549764298615998326022792,305895129976429699126928071,93910044702912564515095669593876157973496793047757,6302196418201679695933451441861116501789946197495619429071,305885979526585640750293712,2387032521352242679496432886482,222468326869545973668160211,2476167837747515529981718930133,262368634679266714182951639,25962128096456822802563099775247064,28558890586300848794977315641631449,302264220284781517201023706,272040631477986096472171232,35049241881443712377145271124763361,84415795567531677508404396564602954467,4413800345921790698,25962752094399687139728229582414572,3070166259093691409269766529773,295005647204103770776642286,74445774203715786664649797383481402098,36749301299813494137588,291385954159734693022900981,227304768017763046341255927,3723878398533872664338930377465,67797524626382444011397843746247811835,264782501767774641478083325,6302379020410953558374693923730888963621042943534220878591,310731423983107889223967488,3070196483124643542324197761794,2971342630513169611492443693835,2991069870379082700797845644126,2069166696128345225447508863867476994958179,33507511276721658901699567054594917,769333740552128576199649675609868674336066396818416486,2060175245436675758910058472296,769326433668520681585643068168144416591106117188625258,34481304688683962324103680413311851,475123491568997776618759021,33797822254624552362863,295005647150023189973279607,273244834714931881091113848,37634727000954654073725,299849023337181873363264382,189996903946144450894823590656993676502179217965979086383286006058370043168792675451478914,25962752021863400093087526690988931,25962752021863400093087526422356868,1852178349983812710147732480902,362693684952237913229599624,30506001937269170547213320898519945,299840317068524611945898890,304676020346983128644854668,307093871986212386994332558,227305210955804592599901072,247857539806734889492554642,276871759855814746395255699,37192960029470452229013,37193104116061560677273,37488324008449295557533,37488324131611509564321,2505892904176652344478271349666,307095495119485308169364389,93912676283409441557987341170012705187055984354214,769326068516097022773736808600631468907868029493617576,769311086206259728507501396711561777878495166463386539,31436639006588096062382,37340461887071689810863,769328991742444470779328267570639937784919370226901938,36750039923142027223990,6302196418201679695933451441861105620719699902884665009079,454574999820961199659197368,264782501767774642820326329,291385954105702490733388732,272040041236183747312165821,459410555597559907776635838,291384329711228145885455297,302264662988605082016064450,411053227052551430178743237,4209142428500966916159241987014,422944692965566191376033021082610506871752070850079938556470928328,3464762923970449178703909296610699426899349948721070250459591905551305,10142403270453049909069244167627722,20608176124192823071773857920721867,19797929666752245540180834546459596,9087618921352024811390322480587725,84415876746671973370733302711711671246,85080896432395979681468193672747459535,28383418782625003474465450134303698535014817352366249048024579396240581584,206050379892671439265848464571390043089,253907698650631607918955630976775791570,85080733846238899944036504130804294619,225987908146235002309253588375153845212,2052663664323876836022251746954880496640989,15612209517943605191394862202922440310777488350,15612209523925131172426983630989572082039038943,3179183572322485750752964518880,691534197289090749127813928426111381808098,37339633152170874708965,14767386932966936104700098025038827,276871612173775768615232493,422944693161734590572184653355820858375670419023558803765675336686,769333376648568428571188923625745264699656743689823218,19797493857452180447151076344538102,1355848464654430032914489186975631932859383,422938465001645093398577866872308399773075955638386159469714646008,220051212973959086413128698,408121692494778977455877515571752571366074967230864096690818556927]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11383717410793247065473533533927235891022282975735500284012804280343894839109261416078031387501184217577443657744912911945045900662253235210226718266967978979704076775951983418411063227082954684891533013811190595781948774677092038965203238786497128222403575959127210954215670086296227725412399165874229406705729547808297138618702339471879260379020068822858217694215283539038774602974764082479552870076608198738128369427294978847205193783526818065691079161832100008158785156847475626612180123877701595887113954281790148242138450438572610635358533028115050900607461061806523060474712303196427447293292052857528985184046129490453170533094253226067867114561215893542180744528739486031308822669343189647733255066970932019316022790176975204975966062549044242789940697560278136943545113845411472921430471045590186980271624677791989615484994617496680018025748408948474279522689238972132245939084787224350263386124259082612998736069282946056206687684696106787424137136748262645568461574962319538116312932226588637724552904018079666028792606970276778716952794260294790689216242492814588738235413119625761228200263005521439246419356603521868087520628358457994171141143563545627526451356954167269170516937747192184258326457251094289694854259299982279404415814972185413010537748268914833297268730786759969787652689858841092526233685620961793410287055494015704104770429437006771000502812678110889563609612132414274834206952325603867875602171776768438805359283327367048991743534373922497580273422347129484193034502398877719598253101046855598437342131441977065536528176344700621734367794797166033793225001232749535714247632076369364563577174833166776921111418257785569806743207351947465455916067029183509048596191507377283465066755537634214873639632993534975413410380118009569466397196900806956198162573761013509389645480944698925791737626027957168539027775292236042365965654036040242476593485503706885538089790866387184477617942674020805516131771727321005105438665459552311861802680569344165177424608519518126253246076441556661004575802848182096465728820856266708831138207937804463701815872211254463581428262162041377297523843483929212467738017437777293671187255095107721413851158358205560965203483423464449712085826661642282303651200560239167534308128464811265561206112345386484708862280752405285985745332326146494297458769096604423471589908544066234950591334963719926442207970330005810245444087556632401909500948153786828496159493376841687142819598540470636105214624147392350338479457126628386434687180293195344454295006286438927310578394373732699323433957591711592070464564221625696686601199826846603349263165180053607729972925921318271110257038564476943495100012220623699427684410020379200478628073835538773022271089867790028261850328039817736866737203053506137849868648541451418482062420788269380328305999763598968488833045792252093873819537590541838212759680050510074013436221004278101933329829789665538549829496328737641653098228170420687244062154737905449194042569796978125525225025102040718883464657787889126011924291723698862373582211851276994034628811710439944409510229506290067896814749652669593185714252825277267779823520680638218960344500446156878903626095504295945334332667853277492576289633230141827186028059795827640534913201107781106265301138292764)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [305886274782583806887896109,93912765421054692003683745663370456721995790197808,2387032521352242677289356567603,20528274628697566546495828275405885,769311086206259728508231632781931600405649225692914769,2505892904176598281485359752275,93910044702912564515075848041709763162777329247316,6302196418201679695937439856134064061967159626539661173846,422941679564303586674058596330954903004066133522729772823157843070,422941679686903230674080523665074124268027344633452614705003013251,307103760846097396468327573,461847149182795861154800791,696982698705854903083654755735878830335138,2228535090779487476296339367075,6302382013201020709183034079401988481015486961237601199268,6302295194155437127244383567196743578776092046531228345509,2228552021201900888468440917159,374784418923954293264589993,430393531643407235837732011,19797890041790804217986280237180078,265991427046897935565857968,3723878399419406473867554464945,2505892903733876423708277286066,51628622987703091963665790144468725358307351239327265783719092,51628206071092110201820549614301469606633790572097390100522169,37340209683300512244923,2505855422014873001692840207549,769333376202711416948055752218742747843119989975852223,31803828511904716340441233947305152,769311086206259728507907114228273173678861669478343874,227304768017760847318000835,2387025266911683102404143883460,276871169560024181851694277,2505885649293406934004113482950,422944692965572178782865756459140657817590501282540713998116365511,295005647258153567937766600,302259054493771569484637385,25962752096817538851017276697388234,6302322136938344362562761434781821746712355548950900942028,32322569069099636368590,37488252021223999972563,28558900518836120726630953609340116,22433835080338885354710,249913038346299138246847882733287089367,20528135976995314944658188500903131,290175255597014609049986268,299841940742280050640725213,769311086206259728507663725319078410725196022442009822,2047303563141056075351601885639641086567649,769333739704673032742981083198188065022715265786750179,22433835009961551176933,23319422911065019688167,307094019776269566512964841,2416686261453242200228716782826,2832519253416520878227651765484,25962128096456822802563097896199405,422941679686903229943329704999622827524500589180067363993708569838,227305653569578170133161199,473913974660849086315439344,25962752060549764262578407898850547,3793203037191682791815397778676,304684285785520993186751733,2466252220942939755127671760124,483584496656866072398341373,2416716485631804297076852040987,305895130102515090966095137,4278471909355921905637562000676,302264220266753909519623463,769333375979546072615351388728649266051028285094536497,305885831952626452662232430,6302370030712375116473817460210743249110400711884325430715,10883787348546304115763775614449047967480784324,6302367043403965054294961659864928828633363138929422149061,11463628503773506410531719731383684695266272756,257528946850100063522170358,1257898213499792219662293149176,295005499630151179220690425,51628868109166129775021164336562541219170975555422984327243263]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2423662367696421141185245875935452601426001519960618797723877960664846267601514717013223546341502578826110675830807527806980811234697112750786985807701323226965084755945610464936687009330220284323750991820486776633345120743707366498073698532648885099092010114958539070112517905766764300949198896338256308257769779033702491993105039979412952923831692522466025914912549427530185563770459882435585296035902343812044362126919394925417590555540832603357262105125379316111163948382909294296956078003794954896936907410218768179934239767682339162907946584666128040097388119110892205150677216263230278406447114616722043382262388074793256935639285646918110522346029326021538960041606140817336438731938041018173215543715940236468375975404414410447105780995248793475301161381731057494595882504677087866864711464300574277134512095150259280945957141783925410261576214947504723395310009887702601314206124770143604517615605020593959801762868113507260735290860759793739427648491418262379330580734387738640356432137651576952264020659273975670896017052989171191977675408522800159457089876710446201113667444583954443954492098758061789303980643079696031057733849637398697090745870552277475036831247548950429596318696124175396115247455362231222513426389072996786167980197075007313051564814012259372921012280729985982497427366383648336775895272967974436781673118964821730115878257321790673186571241181500859416983314054979273013696725530354134928974565775817475363542185056435749898379436629427898210441470109924731516171482151365161211526723532726897859548153456042450517437808583676638120158888616207091341431777294572764178759132398225561786102608294870764698167851681240818448688725991019964178162889829152372616465029886682156169322759096914122905971496170026989063232699136364529561620945126531265167827746072162051874561024822489414775918000605543247073999140187727389297418024668734702333382005983026896409474765907863437492602132422295802993043315807965431250945220069027523219017530252999144420835835602855541030082131161186800287163190919345460635350204718340187277522724645586066018261199144120722213824381096457041622560026885925667070430872748684596455785258480920800566738880254122811463549209835714175623909030371894794812181808901703883480578019037004460172974193795097917380853319785469942293995368828699759743692136558537564551416278214175850095600705191543092355277263654666620832608143725092647416606191454305641297859775055096953867428288402944163075165668043559558455101317051483573839356267901251231780258401100782577196371927770051270766413747744928895772700157504172307788961282172612435384983287861672694027385501337301686571557541095746117318561286716820789930162253103427875159809544780561672079943293372224438557051929736683786568623555352630695707537541511991736133152949153461539099035435806172946750183321154263552646989358191118746762736413126749399330024505503945613922610054749196145638118215094275443332230435104540418894953389313236489134196466918522914628026780146999591802595581043118847618878668832519815364551990258701357048023738065526305268223026135084357775106040626608707843954014128498263410567801989090782983906105693522010073954519248)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [696982703574227486886433140666165929944598,85075865770817532749033080858889463320,2387020430027470696815352227353,17850382531872038398223483368842782,23285474029140240649479316111664674,4090275999424091667344141690404,253902021709162212166837797,222465965398034580274718248,3723878398533872686337485448746,37931064005960353719852,45749042318667342390830,3783299521305122741461758977584,295010370147117773816505906,3464702032266108142990100424387417421079810267106077061854336009774645,51629088956157523030672128071327637133509594308949303906182710,6302379022968447635566136459053534452806883435114313197112,284124281611710407660217914,3464669121170502838566578738052794697002390896739053064992620340717115,9637101272050915401085793608068283689199153483905358767676,9539021557435498514150859398330663901447554180085608228413,10004900201858728727091796894584357902270670919476402628159,9833260701281749174955662027543523273705372137791839184448,9637101272050915401085793608068283698202173530152338105921,10029420130512582948825530447018762840205550699184360924738,9735180986666332288020727817805903476950752787725109306947,9710661058012478066286994265371498539458793050558600488516,3464669121170502838566578738052797355782901025064928877848413620807237,51627593057908160069086830885005007388460671952447255266895430,9637101272050915401085793608068283698202173536747528824391,3464669121170502838566578738052797356756575540378109348009518190241352,3464669121170502838566578738123580077328144411509012052261451300283978,37340209683285479630436,295009779797226828402894438,28382569440628759253537413022797570975594535912148157239102873489081837160,56377825827973983315561,249913038346299138246847887142071051882,3723877189607782855722345997931,422941678877730616396853983610435325115329428693286174414395156076,422945897090099791228602248448979157315187314297063490720900753006,302259202175828145889715826,2416686261453242200233012405875,2436557382677474330519436306036,3179183572322215534766731339382,85080896283817785163665322033730823800,28382569440628759253537413022797630865956701590494912968575138057630721657,2466271563903627561578576094842,642511599809138600658772494793726065518203,31732093114755835897468,2386991416988733892787251750526,411052931922660649335400063,162184315222353895374032518914072782464,18255842529252478087832706872780418,302264220284781517737895555,3070215825937757376390993782405,3464771153903888119267064792319874370084933834027134780649466970416774,51628402230521340946385990182475723397334779062851950264985226,3464669121170502838566578738052794693756878505297902785384815117084300,3179184781248305365373279839892,257528946742000473761556117,232137519637010374876735126,422933242330389633962576556689531289576518262534899109862355412633,2228560484125450226187625211547,12489680556308935664983692616885987647689467549,33059303885337755952800,1792733046039857280826529818273,422941679686903229943329704999622827524499380254247749364533864098,307103759801255673231877798,307103759260823717947418280,304685908162022016835954346,304676167740719142908241582,28558900523671824005078462306887343,299844891680750355571582642,259945322245334287285593779,30992789678531565876379096182630068,6302196418201679695933451685299551765033171830304562128565,257527470606111626542818998,252573441568105699873661650736127026874,139218781199998666204364634943507388860629688002243,696982703574217560394166525173456816285397,1904721992561711479234383769452764779335892348927240492582615901844692663976273629,127823729156632907267179084508615915613866037011018756644494661321534195249047915713210081,1904721992561711479234383769461749726740509823128860235812702818451033800219502317,13871760494860150426920839419245234446411769590,28382569440628759253537413022842254143066769430423533577245803504823379704,6302381995660681484230501763884773198906257317831474849529,769326433668520681585643068168144121226955587954583290,31436620998791220078331,27747164064665387050748,36750166096499361031933,272040041650622666780878590,305890997725591199973975807,305891440447448977056442112,305890112173789270858409729,93912765622503182692293726754324022342627446138626,285340291827831633759872771,425564321925098646422988548,51628622993689402670173168497431018431904320560130348178384645,2505875973606628843156866246406,10304672454427731124352693495113479,10142403258357445366362873000666888,2228556856757407233812298639114,10385831768339709429784969992775435,422942081544124694208223762985781840178065233229379410502255814412,8276074915343749669611879468181261,10142413177598518121249085675251470,85080895838114635157125884663571359503,307601119606061772853113966342349383729416210700275663914613002985485040297744,6302367045962395947901673561997604451869977397997845522194,92085665628273941597306853964048855149055813920565,232510008857630795804978487482758102850933181831124851770996937094707319875383,2198807602513800352874669483832,36601619197037461153593,30507200387757775583611032619198269,2047303561842684755108614097231221586863936,299849024291916394446759746,299849024472097779044853574,33060024428309432411976,19797979183146072394007623774644041,3367348040737029935094938871627,51628622945798917107322570308877139380934867652370737267124045,16876708002055585573992883529361232,10142403258362168183216707211077457,36601799407016607524690,2505855422015269322861316974422,769327529482445690179600501688206860093072357100791639,6302382013201020709157778341784364194866653654394374367064,295005647204103772118820699,307095495659967842331961180,295005499630151179220854622,2456305178560938499173879949151,226095842198148417166550884,220046933004872477789661039,295005499630151179220658034,957903625628462405633639531114901940245470407496869748,769327528322714376405578717538857946873786890353813401,33797804220431612356509,295012731618624761379268510,15416493386689754300513593473181601,164844069010805937528557849649243531173,273244834823031467629717414,93910044702913893824320128127793757871896798865331,93910044702912564515075850463989359663417342207924,211377978956722388456475343534238263161556141220008027777679727367099581226493659043801015,232135009168210984311367608,15254075620891415865506705872922554,270827721071528959037712315,290170532924146211953092544,19797533475160657814064725732894662,51629113479080063345663801410549207292778125816586108371642319,28337477852034372511697,51628990804591831851885217555045293934211489402472005740439533,170825270790201887028103748114584610801,3550910067162616152163294586749560758891056054717056104018833599938962703041558136890115560720374302038614565339773544447]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5229211054587475472671327605650099895676452326987118147461981817670538533844461977304483941169955717241207111785904670018383413345223581122646285281031945794683816903230533103183648272955879228336316460048254374503647738568335933055394351901400747621733506769559668398288273350438446175273925889152152210968763946706562124431361782569719406612466274473189729876710962301178319073433488995715387445876927506524870531310744263451029590015938876263917395987702025580651790989734771155698462822329168548701772401578946194972199952196310220401617804864118855482900914360040600442201284390374388811304402842120518769018150503509712797384164342303434644782734208287726592422359581238441060630066734881271850757775666582985520749200943052653066477514574680472848095141845942471253542595009088350788854860009217823194877458697329328420546009643111887514528475085178870369421610160718654800218282536067524398658315347263436176019716336476405067145449634835263796946710135132907210614838665876275708803635854054895103512055524937072077064285726118488511561770427631110468359337789696577199728881102044714910150694145378303425618073318310053956039796778692415304785931537646410988448798973992112040928873426295165233137770432108857005676097947401842581138120189748683328218404481954434370075940281094887813419333592636982179350459380717871401098506105855363808914081025955326440726617865159400052832684276922609149033561357100897119972326281588036088193877912770047044536134799730367610576460606290668638148736207762362578709674948221222891760356236155597838939420587278404874344842886954653878893240967994013562216199535787890100674152294024361355227149490194669234900005772426703494684771146144209739956296202909596128262662539040845538877059526357235930877969901479063322027026077315990729953159561598938031190791622631701998601835397950200546397933738907683794029184097596486249256101442029992791671959901384170890310707466428185178106538825060161347005053482240266497857694694931150797194357624087793664383339910088306116099072568939064034686662833726654646427750245106722711086815673270717265712263801633364987422975144961203898314152674538071187442788052278247582664019141506090684816814503601629536829267572742656232831665095167864616695027855549396935764457570146057284264757268632417335183355260010466818633681520810279817244371208285707839741311914794963064059477048183099685327503580936601696705742921981184377625002370468588783877951123024819907959934588678106119444746706241638726745345322087749598086071751766015135849253033855471555141175778966234261147513048362451404819301418103839418592773472796576479987697277687096740351627559865886420661434883993057888758267166722151327341780522058358111444548318977689196071888233616877787200513661996056428249541213228085962653836696388612691730769572839646660012044573304534351394796769966845738485079670691738281513508664890899741296282463301367544122549735558457785335125084259147809052280836651846442926684321028288974190380326452979808493896839180196083005552185143317562462144604821135120596486546045674619150844570134138803153316045272559171458298274508610893799107011697264004940709256701547374444599349980408209972266301463287345319216888729650765537320677764637845604072627898131472559435873508812043054462596353686983224486157936706819472308051165323397274239894208945547538633172519761127304234783468040067504979704424408902971649353938472707363537897495246066007649755753502851489492231469164854059884858855777804383970605532257128170525476918975332353929)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [307103759981456849305905229,299849024472148353088268368,30507259837898603319098197885757523,2505820363018926587807552940128,305894243776030252389771369,769333374329263701346560776563107647601728416730491002,2545510602617765359977329207430,25802975946865525934628337833769319229934463613063892931962069213026937388666710075527,304685908342293561117288585,307103759981522820003571850,11463628503773506410531720027342360956070439056,304676020473101509591967893,6302196418201679695933451441861105621162385687858224048278,3464771153903888119266334041501208918625831991610776639139639004145815,2367221851732320216593109100697,6302381995660681484230501033569460155032375874935135316122,307093872112330767941445788,11463628503773506410531720027342451130787866781,252573441607618231214372233678394140830,51628868255845723858935227215395125375796743434956908979988639,5709671416650001182430174320750046927195121825,1904721992561711479234383818588408905157938923787382909769352763362620511429765283,290177175950145429935925412,51629088956160081372188526093768109188186902497575811436423334,302263925118853128750180519,307100218206544118195169449,93912765421052697756012149936302345277132405909675,290168910637725959495100589,37339579102378276300975,2505880809309907299473466861748,308313423580819617781557429,3723877189607710771740029986998,1372183347170033078627703733205194482919612,84416119897888222538150001747999336639,20528274684314352480884928457844929,425574947808184233476794562,422933242330383647285959318609960614719596037064191510529572350147,85080734143383199721626390246577940677,186110094350560027158496717833534417099,2476164204180808097878546819276,51628966335563262769854779111229737452227370983265147783915726,33650734734779392108751,213351479155282403686395988168559831251,422935652860073626841900598050216923463589900166146222805933795540,6302343101084856064850496741798490724336270585847715637461,256320610803686895212603607,299844891680778949317241048,2476177509301538271429877999834,3179143669062061910571241384156,270825063190952745406736605,299846662568260596524951775,19797890041791246993900453969012960,469073844055673703655155937,19472975300166533287449279930706148,305885831952613257985698021,6302322136938344362562761434781820537196240123963020585190,18256278320419099347183525222590696,15416493386690197022371360354740462,3723878399419406447471489755375,28383014330761417360300122583327154296799122957293126373833812304241010945,36749283285416058595587,2505885652245102110209297262852,2228539928253491229706305448198,37634745028551598254344,301050276248127125394172169,227305653569562776970373386,162183666115914681584691928581572012304,51628279693736161238293071992328910998408262321740306028341531,308303831273901293109586205,30830530399284500837753650449656094,30830530399284500837738257286867231,30992789678531565876401078630066464,691536856232048340511687632346929394362657,10304662507381364878620179015969060,18256298122621367925345027650791718,15603482563065540437888071839430653761458211820557968277968084231236615298227774892343,137757279540889691803220888449577798779914090850623,287759176754980183470483776,51628794648155756505196731308826343952901936275216480849013064,305890997725597805096970571,84415957876310391371615899266912561486,10385792145795528748373012304931151,769327529482380352641676033933249308657147225098856785,2476164203885642158504642685266,162184315222357522151095008639450753364,28382569440628759253537413754886516030033004714145927826253383062108154207,85080409565408413800796561580231371106,422945697399947514198343119240793615329807641585817875523738970521,93912765682392879026940462267789695834557831883225,1377625205611181250367893848319298027792858,3464769507595812703141470996057971788345250772970188592166837893212671]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 11194274062072160789396021426949608744030700257988697456469644116216830769466731818067333517355195851710315243897111637819829634512430916994804794753983433700698739386517361458657142485729182887672385031516465753303916754031180502787043870521108267870084629391595090664879945856362256750361925565342220923403918261522635159056676152273266443499747673592343993612503960326758191903936380483892518093532220608954729489379881772491111774222886496863776325817842812564509888920598918928996921651910659350746966958167169133311288728017182986705378416991101635526039413043950268294679884172751151478011348785982821579503102037470123840629164343691023145360443385510021369546692130777795087256982001694719928686648843891356110601608506867488828876821963009845163924724122023758343688170219236569397390642990590899404740218998127279162798769043760852725526417038677957519000749088862366718553853446823245227845530421683907897166076516116555160260331497123734766934612214112320288646518973731201877038390768191513277225591644012026577867840609214934772607457036524887416023714497092482039601645959588717953294381556206900682786110491517147292854573845190297276544743841496934030472957904328138868209545013334831339340636587339925603597408037813851135230273367258993002178096586987788733434170355065243567341215212521321526608173546613848601199352554190333110366437413097838395925458882087615598541252891066289682490107228851088218925057360655966106054201340365352351233526850374515428288513835012168424893498987931478413576974139906375783208135555980032917652763287328155346353530027383904288782787657278263368180826201915753013356936370360859690454306140473542845700689822626385508291544696449861956677333946669860771218215960054299040452791478774413726753702875398289831636103211899835809461109693920726058745301588532123449892298586116065577854195145634945794489872067106371778683890506888765121618857806044816050358334812270451545383482550378965735916395976939897957489561087983210524384680905506115943356711156958387212368221635518863858401384361125265324844839218658401142330999678256836691938014011810423786358246161489495371969711944987945481343514082942389058995093566307589909127343359512871740182033104385543936405556516949596860856948304295485552132698644949644690525588855769451262179030619742609939118018772586173390394337927172675014090049507232594465507343509716452090115424956578781576755247417909081286048676310503818473941296044210129336062116032978580536707570726883820638676240368537622601815483113796680142502491643260029121372022157751275779358097271382790323015593763072951140577763078330057400672908912767148947755181751390291090625522134695466639033772612506664399112271960213448052873525931351919683548483502749453748211693246035226014807202403756334925134880905053654728885902795068881594582195433445971460528964585079593213997105207227805258794059436380002753076179577664073675042456173207848090537485797925214298012238279607131079348616565905622169419994366323986707319282792067929344081199570724682151563638713964276711035328348492780486940339047061090818611344062716308615504399786951024211803473703381529423811474083024578715429370544084617040)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93912765682392879026940462267789569634794233670200,257528799168047884085930632,11463889843954777338844051514566808792615627411,26859630445771010321069,232510008857630795804978487483123745940002975174029589483239755538101544364891,422944893857308715270862311691753407381001621866073166129604766664,769311086206259728507501347150432824911781907046575103]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 289446452417781395390205613115495726573625755663722429098178404192684596440915034078497959119487549992272508622796980647592248887392349957555869631483267636182638688307369791779086187142464293075107707745341180808768443587308779906232406481689179052991762113151076031900658101474619181719727530456609270571525136299025800748063244876395881883516246044862081879028955382629861855525873833804377315243711355230854026837806330362208897155427751031984255587275990416975929904450199941997418368373700577339602940550771190483634544468295611076852786331985946850938477386142028061495017883854301961062353377213448313996078157439436999566928451167446737231692634083797702547557043760080900215661786082104062040670711531323758644974632005546767851362793233153752157272354893648316648282368096238403035036464485826187302651187272382325108786213578515496800191446668101203960428913207191928985717729690843009582340617763511505860604486642617529918489328578853615076382250906410678378758349396430120201809362544076638658958197858299175851889013291123509208556309845415503166092542508075916521849099064637403941373085316448626488756000101526028379350660632004810852003781459297683572584267420193621506086680351374504879318169388124621112927267210373575960338862625962801914345093036542347572329677296548405792808229058438861515514085920550810674030591508452969552793029355977792671691288826461403570533003889054081019903850258231356540739859968396287725734040249399819866482683049125554382170713984377918165801286995584000738116786247995169624808591146207826302578437948644462645909579292644570494763068755575537077545169129043938966612189197801989036510568171559352460814505036676351793424123340556473669708930879171725389846062566157973974054743024867797456760044901502596255254304243621993961383033773365314688081812279547965774089417916059270721732366451259486651782311001831640985443587083211019040999083982951734567711043726700136964050071536454925529688382569584323170041431539893963029500723759964070002175733217395607117896768297330265889587792842891116501491829019043110404688254782807678574630737108201814689304725540816221975864930234022198032900733688625338613934678865387480134512526873661483904019924222852429828127934585032500475656173549177662604295677679908744151060673668019057208681117537094409780420663357236737794363664667485037953652167511700297676250168232546581142808049865877786929546940089556279302837632439447242166338676394629651681540806775028039162444929247851627868478742432153211190703117899134397826207097008282701540781641630836571384570061844124254427689288179035421544904585172303803452931260844426920153819060582133768685805196505104029328489785318801998039048290213074276921440162528290512750101969214819610478263672976872489498291531924556029573990608814859446385351501317950567111146380174821744)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [257528799168028090997451861,85080409258360598431794585271657966716,1862087914927247936883016477822,305894244748919932557601960,34535439787401395219683,290170534095339424681733348,30107680711777067642085,1176403963873402758921605665047397911279193540515736810,1164431342460388002215681078897786120782172141123677419,1224294449525461785745304009645845073267279138083974380,1188376585286417515627530251197009701776214939907796205,166172485670591416561054809473175432430,34978161645170424458482,15253956775020424180203468629650676,15416493386689754300491601089572085,15416493386690197022331776322153718,304684285785520993182592247,1399368713839539356754360318772428622179660,422945697718739515426463300468095136622087127790132026408189734235,186112041659878626689416888997833354592,22828264260833782492585774032895457492144065730158084598364191762538258137011614821737,36602159508052907961706,2047279632250057444746616971275632081907052,2387036154918481664667370564974,35450834006614288570577343937655999443502421694284893360186850331904454079,275668146175924032565718465,168162595631566193864659346058382159300,93912810022543094817258433007443670551708399218147,51627593057908160069086830885004947962502787755763973657734630,51627593057908160069086830885004918232594898983456889322483175,1221301294172208096568822863108442126669958866982579688,1188376585286417515627530251197009702803150018654416361,1221301294172208096568822863108442126742025258187271658,1200349206699432272333454837346621493372237809251167723,1176403963873402758921605665047397912378195010467048940,1185383429933163826451049104659606755305028448553446893,51627593057908160069086830885004957851512449689894561498934766,51627593057908160069086830885004957866021626299289079427542511,51627593057908160069086830886059702594997650556400596262759920,3464669121170502838566578738134475094838934866054460005666030925426162,4583613866657939148740678524111947174808624546233947037305576568270324,422933242330383647285959318609960290161417412472406792934888386037,422933242330383647285959318619930311673798202159192246149740670455,28382569440628759253537413022708367993472402526844151207509599021423668729,51627593057908160069086830885005007388460671880380865135947258,232510008857630795804978493480030383930412466282639515350785679315151047011835,384494303865217058876579073574681866615034097627757384359271329560645699284477,232510008857630795804978487483123745940002975174029587064797676387697949650431]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 146635005129297769343750866304355282113481033491463908157306823343697844249162301748522360343791796616248317836656727174850812485103702468198877824715503906945807939125934838995274053984281157274153535890314836552334501185921418489803531142480901976210868507050088731474724812050997269325410269273323843338042851367642862029742322025942832732221762025609673097225723351036236393812510268265552212363312737973056471949771840209875927231904079508272957601851390957065361809698343566790667440172695478170388715906837938883204740592172214505988738767992008640861976517582286396827194946544743583987344889128828049987985263403981706932843105318872465777392478516638526293755450247994423426710409475108213414044762248197327920325765205233703900398610881296222554175951646578324589892289776757874496735422177272799391748953333623932445556674181948091223383804383997373958875313533529636744010264837205902626208084065967746844062949552374084942838454945750262974078222604372668925289981113269442162045985294869313172762935747043955233511466247465725017417443505173660973288809217883896049937796339517379650936403462470915956802882724818632609764441128990022513478743726353543150122249465200368749337536694230206590288556240478675752044955301924663343759681794365722836821653406193594229334457129360764876154389951386341048785666375123195721911737827267991673457360668791064908726552241418937338273904045397536658120891587284108373706668585233505798306426325972665294253204809693700064417296639451242426152020993131247874906760865080028547980167862546965905040733836523090014379698454900308438231929471954827822853080435492997024987730832347884537170106186136871922908061967433541671183178824915005542519163593483313584410210893014910124667936122240189539155477489337618900836188122557552952279848363915721305314619227983286694355784256549438346316869474625479960197244418542081520386156225426263405164726749631020457993526252176324388628033832631774082623542949767153111967656027806250813797225373409083732090699257597907888488143372363832000854291083344754939317276102580131966117487274394740528044905274512027159493438225936866261282337430780827621301400689873989438928945392501638934487833457062230408926975746169989335233797438211977618996873439578273719919743304285773140210727707580605031811878367754769580977335371463459070670423486625992592787153377905294819117410172574627685677380756289399937381832590642953356575539599655675193347665030503460987759892614194548464481690396121340082710880228275806236643104335925213074631155669371456294918055225155346604164902349537851055578993999441995693762217438853590505354582869401233232696646764628855390854087784682454062311659624438505153465583854106385581595695416658628947517467348333317534928203958223991431475420216335140876642104536061651422187838990717933231564502899242440058673358142821208347899725715416122830687245119011900345181295945246761616297310057301570815196636191510476571907565245045300202744535760401570971128822177382438324018205386711138649777233257697083696098399133917135896814)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [898039056838629507665929786039606280450215577293827588,2416734624242149630103517408774,304676167236186241732947463,34535439787402737397256,232510008857630795804978493480030383930412466282639515350785643259965480545806,92085665541178270365921982667565519034531421007375,30830530399284500837718460707810832,252573928623278292400632431446867750418,85080895838114635157125880259350736404,2080011867345974132076659447647800379878934,301050128674154741286219289,93912810022543094817258433007443184132144331763226,4090275999424091673941211459102,3464702032266108142990100424398336368508053661302795494860814118465073,6302370027423996421589585133126426238503369650100304784948,422933242330383647285959318609960290161417412620250996690874609206,696970071039894946382862043457019874258489,10385851581423638838244436716858942,25962752060549764190501019967270566,6302379002505328241431025881545548264491703671493796212395,769318393937481058262339944506230748291000566608572085,422933242330383647285959318609960289765243958166247898606544760502,51627593057908160069086830886059811537348918362549584758484671,422933242330383647285959318609958829491173616246033725090645028545,51628083471448840841503447657717642894263967830868331882360594,769320951565351835183468773927564637404050300299816724,2505885652245102108008663396119,769333742425592623360914862641631237860117776329781038,25962752021863400093065534578929455,769333739704673032742981083196974564626846502782152497,3723878398533602470351252270898,23193426197064901171604573564039655721086469107211636017748665451115796415184691769146,2129510768263911259776335064891,270826244899466171747708733,3783299521305050683868794793790,769324971676152621439765720045801909077625482306301759,769324971676152621439765720045801909077594695980724032,769324971676152621439765720045801909185733863595749185,769324971676152621439765720045801909077634278399323971,31879811257309774589767,284125610047548080298372936,280504588657459513487667017,1257893372483076767402978750282,2505892905800091855576773013323,3763492480381408760679576809292,2228549599512852503118748757837,1257864355311836881521593855822,2109703731620454446423601917777,10385237513598046985390305850470226,3464669121170502838566578827500795413822388265931849116134083420139347,28382569440628759253537413022797641760974780090324986558008365494026841940,28382569440628759253537413754886516030033004674512499033586854133635657557,3464669121170502838566578738134477754025241710244454115707414417190742,1904721992561711479234383769458755840502627546809041458321498654081401750293524312,51628230659865164191728269226183791025096506091006840890896226,15173035116577784572363941567475555,51627593069882608403815083810512346673032130177768155925196780,2486041130340668893880459800559,6302196418201679695933451441880925960270115438356884893680,232510008857630795804978502460228488056817454290051512156269237404468591243263]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 126273843769760498678263837748886387499275508377235706307768446647425578319993490590070533717229679032872577139676618395945567493177929062405444854791770942849976149372292465069784050131518895331738500919208814560327844443343729840689142690134860679707067336856045436335229392585371508259466396846647421432073724827609666779918066056581761623542475447840907240947582809749448575911294390411265062603485165152184155185426727029978619371526087598170873668994334972529775551114469525452703664061320939182015876202237851825554800305685095539899425424127913454818582101881814002441735236698931977245749194251311015523283874639634504716326288314463333037920851817336981693405838577165274857779008984312456387680803983175544760820285858460930714405692314982147189315145922316909358281123388209051969394598722203988459301275678719295649471620838105637533591815788035912521152025126940695021898854873513112089750084981582115066945375132033052036903216087078956248529733326990295651045476433816836965168172805840669104355262384256565737362985113544866001139240419609932166671432368889372944887694754224332070833995695156907517996979517401704099525248060201037470092002753647821929825354226189379957076063366227879035096977645072892646687622056134329132527765979279843336879067996378226009209359494892055659592516520310934155149121716299609257534626958527881377178327255385280266891971750317915114917782291536343621455851216383478298868705862356443606416134933744725598592211423633269837426290486494883179509496501150098929828616971820814338591941768030617778783796587682076508531747450159466084193044406396931255400623446899475095520195841538853698755012344515838087882527114570358069814001187970683564599738233574008875210618630076429934666832101762433587941640188424012640730702295736598527718269160255498881666082618552775745366922450881916318562173464146187544924843182643013302736651180727656174331522665965174085673065218021669331417276704304072138089182453846266127617413803094913688643649062644271196290302836307881081052672294170562932958705555837538960197169935323639335651912182667168489242625916421406460820921458849999885073795501222371143431319806888074179522765149959855572518210227913146207335946650279682817354914307838630837912745141180137125764298178272131937696553100396315227960491875773794849710635818208907855088573673994414406017932254085044769396234462985755058800638745570693880840989432762318523720163984508767223653350430423441155182018234967126035082431732057175338302900852661344986336289777254726020233660641774509116841523523588050270241991704116810679073841488047111897012881637418006520868140336681555975455453068433280220130633084077828666827135895289046220265508226296702895443498156188416666902007129855552384310356394376078096269261601875839571047169275883591928739556437084659370910870425204153194285818732615048435096599840891505173032848253608323433561148785651819898777999672168970732992524565522379296718067971894642120766099658975006757707774316982375687490083980347153445722946074337789951868495207437609677783853041298)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [769328991653159822217144749773264969128640785520439306,23204037341696174039784774274166796,691536851607124102752367858209905695305763,51628622993693787353496570635452587589141391001955190768578603,14929656102436279525083733486219310,46773628239752292383868226116718351374027879919795,769311086206259728507501396711560744554582253598159057,6302382015757979475907652339656350764037989501899011174610,422933242330383647285959318609957855866181954136593852099731796179,499301269460948690666631380,3783299521305122719464814522582,31731660751601301827801,305895129976396709213679834,3464669121170502838566578738052794698219414716840245182812951664537819,1881896165367455693405659705565,36602375933722696134879,769311086206259728507501396711561187528641601760145632,93910044702912564515075854090766746449707607011553,422941679515263729366350152863487798155064489201423833746147389666,280504588423245939216593124,769324971676152621439765720045801909077548498507018471,298638475717465376837382380,28383378339413792717505096451359775051366336186146151223163704741104890102,51628941668952091337686365537382143324927573872041677821325563,340167645512955734634796532356964514932682863603099361409868403192003793039613,2179000564984305291657923145984,298632719864896031839662340,170825838469883777122137732508514431237,769324605319439714599742310176446069603737719014699271,305890112173789277301158152,272039746034283752553623817,769331915280779126331648314890114717416683723581305099,51629113491057069754206945857921769607187632041657507274731788,769331182076807704992183471028603542483857489968509213,422945697718739515426463295020254114698640319782342071856448057630,93910044702912564515075857717544151250399602684191,769333742425391172876222019498869008860195605074850080,51628402230521340946385986193980419845349932065543819841253667,310731569737304955201270053,6302322142054135332883757866390175969416851164601989214503,6302379020410953558374693923730888963621042866550421598506,526613085935843841649659225250570045441231459300458359777663693099,93912810022543094817258433007443184132144331764012,51628966353505751122498334880153482659832858511852546037133771,3723869935314923277035865158092,305893801810869579735675341,2505889277988858723427731255761,253907698650631608804507435111357592019,769333376782552570181334893960332783578803857849233879,35340406017346007387663412621365460742100039543916523540543063520070513115,422945496728881329089811807271073062681921688043406677587738767858,97344406566853886980101241734324486572971816092810338827208133546944863906626713762374210373819052537,253323578531037181223627065711605915074212076310883537145173251203339207356927]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 84337398211216068392675336249392202013860221015385163809750251738604047008688931791928957388626408125227711483905860613566891833430783750428567047819926618336195206885135235272561475337474812844709246516434986521628152271565140921365465423222525745696770780328877728503134109899043505820254703986795866161062244060561415573568924315668015994931384258798164151636528347497409597991124155984957760656979571647289952047739849181977120776325106482846197305571832873455572385242553025687120853189123010156382691924100307090724485698284189672270645805184763357589230461860109616464665081269663537509429804986173474605083068412883220394179382547168160802232944089323878297691218909218412331731980390361959626447641422709143953148979090230039756412418717122516808184183749240130551530673842902550039568057035854317976102759958427069952098262077019974189134865898486188381403553145780135693933607348841843233545749510451759514817468608825665248170091807726357106673878735953799733868022316112147138319036178171282575324472205305498148305798526029588669257981334434039727242891262533655838882402408196693731414537376291253134984070096181783370367610512797758930252329354913283385079452723272064305700800915964794866149188546516661736141876505524442584819619254410814157028163259687760762937161182202323042077590554822274042036263096764629723356295366510072284417155534127818380628807051275302069530089570402556723586418700862488365203540470205693553453434068293390699261781529369041942470244977433302248050471785734225913290283169343650107240129661168372957806816844766608760798840627821647688027333751972815154567592699060861039753317535440499918985454752618538769578107204281015390320539960206815039484603458358139106778877746135723338403066554270854514456100353449021065625823959785857646682159346374886835919513333864546079174841126932945029653609270813165352120688000312809915070164993972406554765102445827301247237952405972955187097607658569717957497708347065230432992325383932327263132491648438512543509247073675117789054665358439158910952974893676166741331734109826444870310801301820600365537568046098948870856378891523877274580972691279835984962668341768201899570822970920282015556900837156792160417045933097805651687592765367201991784663080830817895674752726956304519146723441945583991693797173469250121315984255877819953843176382779206020188053587482973788767196173605570922008406597605106070690038181618268954402975840594481897027831929139590477443870085425067656561214420502097089712069191612846452901861070445060706671923276498213282968737981368607945056483222936523827573699459443715366899816650981951092642011085314343447966220215312452200374741077951155790343600367350394526176435152581134523132086319659313388969854952447705067617547891484817234875228551796530872071142128553928905510295501826249923007226130347692877263739325042376939035956570475973323608456178969051082089361092096878777737536488453383895874829801705517332316191322827092336461154863989123603525)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3179176318029355956080250499879,28382569440628759253537413754886521475880428013017518963718950592989016872,3464723423825353318668648438997709612036377476503881346719744650916703,232516856212354298793738871572185199955021121076278821391187458780311328306026,20041407713677123461402894435005333,769331182076807703662874226750939737347045492247507933,422944693235321325527813472408656002974436923854490708617890903014,769331182076807703662874226750939737347001510439695336,769331915280735566865206787194399789940992215470060522,28383324417867721730437841679963556798014676213500539051757496252085613558,492571677824621233045502133181122667936354826619610208016639924625650049186643977893488131748016629643841850277934079]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 322664950278474338941037233191409437327717054826320026563832101540929089198828453707391931129966855466190111687574446920232629044099504438337103298727052640026189458712128702965391223476644801936850311158261389086309697794284509135825728616281523174894579067603015072675687089919546448824053625455696604636919853235947855432177087167236339602947517044212647717779672184257233808507059339907339160281733987804738865530954129005792060577547427123097187054548266584208423939327173222989062893118461471022150243066918976880560141810254768618926492800504977813785601236627368137035348563660050364914032917821681922701917895815179264780223474008337931414219785760530552257685629144058217695901731996075348572895016509235762643711295515674535773220021774641576357666647925981932603212368965090287184776260591153746960503343361655992320750799302807458649242768253689944173282293366938805504928303270011732898050807646168153061417946972967142557253905870465178461469854325984185865207405778876684792129119459944040746223867498940433336656975230090384787607111390506852056200029842179877800451275970140138441603200509614074746332970342809746255542841408734071521644320731281551255676714345335074277883202992916007435490867789998647424436839511556429953250409047857291124969895180115725595092560180833725658636730794959196286404883636413781908076438866676098653791171716931033855228007189828702842954011990270158053058846301860096187740757640003781684890911470774799071990252801371926998765648095147111033075312281946670518756756721704085611606597686682733594958765607857641555890264932152642816650360800986247991923714691559393078261337883027809202266902053809169748367091451203065899448023124170165198977053033771307339614263737408441001471922740684997664477574146323593532713136986147777984543164675307860590684288302693904099296961522990925194979523226035774601067460718528618543497654926592469357816647138179988587511175896713744877372144190785671762838221247044424016571466645168431229481070919777498241751709331805040820639220101791457614953998519498418669587940018485612557858164972744390031864864968750428927327451573201493509116835375626645247402166146793928154883061887921654908306379587480668548592485359001378308887386759557172594869642946318228785990089572960700703623076604735210683692024563816389868809087095652064094941110535169949387869799166938487313616061507900120948373689906114696112903088337052048418884513051584718749202376504539944098234118782726876574976199889270249606667074994583943540237985278882693722266179455385488642471893360016908420663334632401860519639928019276192196318759732715020461515494499103786696488187048970461478138302191777910584361228039002196020991850723139702991264013706326135217247072765097833666303400981)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [257528799168047884085933119,6302382015756552032205656406429210093934963840396391887949,769326433356217692002411848924582027516630679652938830,28382569440628759253537413022128494157840989810255962918023103166143444047,769311086250888442159503940949785700951891617487533137,6302352064107193576052388224678034910422091842488435487832,249920014593915945603416079047754298458,6302352064107193576053717533922314992373241066433857991773,85080896392756504340593674185050207334,10385792160303081305601933384135825,769333375934944580223961311500874915904794633616766102,51629088788523648864594530733448583153641048400914329676035257,6302379002505328230541324552403079437630218299615321797855,6302196418201679695933451036163354831420073676310783473024,769311086206259728507501367001000686788735887987193337,769333376202711416948055752218742452478943054477407739,6302322143150886096085692673573798709670437684344962430460,84416120086082913803342902408424961534,3464669121170502838566578827500796078598685060182802049418496061126143]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1126721607061160133546798677712529607177709495295815912261727130252366625467817836300063432568627246102213764902354504014769563803500152420602145978608883603427106482536801888386925492088223156084782843742020108010375026899266355616904645736547207420704342256647131984509758755799166992047785025596776571658944218591178427664771791579501120690520600273943564227087319013071276863985498325606740852983023517220100380861763341213689424422848602362170509944415157525836279867938772959582206293452898606870660398998677687130074103985802205594889314318626446343862149099260776017672578269895036221942715426469513807815159203627410543326677293507958971502878656512114859263168595445042726105317175744522100315117577607862772595992751741920220305968099368681374961139846401769253599484482201259296401268131516705091920400753572789047090426775794985590333117583472350536325584908847870260039829737875590990498680925961328188822497267577751882006492725698912230184024798000119334089629620145080955634459317334537796400164855028194618178787109670681025169604656444283739961743887723287108707668341842913952619652482505160270833645803907107290765040879903029656282268408356280179765844786861865889745528513140976715900589764393378585883907883742947561175734369454680167737290831678482092901167522392954239060086456664018630688448037845592914753321567715421117459236492400904336425122747092732872426594066721532046549520684997076302810908685878576038220023281448306014026341426495052580328560419884646306161688735918445744732265633687056936993844916772195907740535919790358537294154516562217903000989377542495458164581650726718014587239584792629402912834443432526391750902924839852039605292027116980536173659374365627825683351309458777951475933902485118040918693715188813271186954574033890195015527782506921761246678805820524864974058481229206024645855849150267296627586984433273742060903419711991899971811067353582157352909968076620099933819577183394079429035650192429684749258414265780566990222330776056846251695918925001193769185323171467906864022985253853169792305399274750887986448074705086050079751623971777528756386188104379191854347821629559422446402120233113815077386038463941389448480514837560588616406170671095482138421220276123871382252408769670318279152083229072578638997886465971129868294960041532562988050238921640835694777074205140979135880752727246846854850134475312162268826389644233919232185124773411770101145736965508764271871665790420420665108456945934761210015536540072591492082851201334837290867242081451053986231592596261332669676138786913738301847581402490184425140569038523785274807691939860561439434121042568775113122748697513904606675750666345379486917828639369294908378704346360398275603819855345362987333445210218794019119936321061661059354184080542800369128018056514479443634193015069527617866973235337585889623058077444545435139328009990328)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [5709682305021128614982271691762444252172269072,769333374329263700017251532275770222262538787607033378,51627593057908160069086830885004947960082869828937505735685671,769330085950585153326869816152626341842357470794888745,769333376648568426577103521224876309809456926430606891,31436620992189586912823,769311086206259728507501347187909525319798026725504703,93910044702912564515075848040824319429642252400322,272037975092747905303885510,51627593057908160069086830885004957851512449870075937236858568,1938474340558784110688535874320283033810635,295005499576070600296904425,6302307166776850142001089004955542676861751789725265704717,769324971676109061973324192350086685643218116209293070,299840464858568597325199129,37488252021240913508123,422939871808043653348457873756519988904114362140366885042995509020,769330085950585153326707546957767933401059473340249886,769328991653159822217144749773264969128555005628135199,302259497341767511475599138,769326433668520681585643068168144121226929181690181412,51628647429807879488603323529342058910008520998140081098635048,15603482563065540437888071839430653761458211820578571311922562304779024431502481733418,6302307177007584637992649679890903608335681019767539644207,422941679686903229943329704999622827524500589179959288597767960370,769333739704673032742981083196974564572814305591211828,93912765600725110965915231036579663851169862924141,1760188081986314260525496557928070362424782878740421394059983933556483120409101038298776516466,103082768510655382248525885185763840051285463161475405519397790484497422299955323743640052677869352931,6302381995660681484230501033549615631651392357223326037992,6302259276291198082974265306591137194532064475048286894057,257532193476997654453532650,93911873592695241223929631269504732792342789240813,212697088155439797036820738540078872561,17850630121091625162952507038218226,769333739704673032742981083196974564644860886527522803,10385792183277394244725372342646772,6302382017585882188067035927642417178524535761326847571958,26861594224124881778680,769311086206259728507501347187909525247740432687577081,6302196418567278118170656771157325658009392292920953157628,422943085929442214847292716033381058317877024026375467512511084541,15416493386689754300498198159341567]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 69825565080372973110126753357918853293491652389839244437312204433621237174499868614252819921753526822032039481064183971460750287995364293683165102212383826056449148652839890859783293961260277550848547659188573185250594437025774350144708934099632676283558061963632038278911421635529117716009122625171456054267230631235156670334632197463558093235028776388737128225517664908718862422567627491634040985504486221856384511018267248770287058953913412355150585298067164686960618714208622766538769475372417614620467547111142320413096425640448566893465593828792907252528500940324064715375301071588605469388461100180343576191720834359385990107378982255397586550664905426678184176898637967236133669030469680233949990609687043962694720186584208660424094311613110810990980251940593934259856600468615561857762926411539579317507629492935099594600668489216188117950933183727580156114559076098483314090566984135751930245618220539534399796303891747212710824761918420407542860028108817538405890621752097530441457910838481347068367496109098775946350255639770554496820929426711989198533850038484567611908465476333423702591257808877063262432380262442539836572299969265163236860580121071863695822897756919347270761274075581112736639552011530627813010686784433551190712491310689648800559243941933573811444209541293346376914738240419404684476175913088014449077803868576433605527753325917589847685495118801113489127245169016260804287104061022817167805290628929503204472647006517698332498046395468772599096718509784022044384958522223169468349795233954005023461676262169471197547225157314154849976282178127691807493179589639628697492709365425888656276697194342002010637102381194201577594311952167554802037688982623965248960742573102752043007981183595917104572120977643415965012078600452956339799217779822952229034871548631799738026415288511803554208253070131100203807297067457602432422208996525923266557396325837788295582347500466830194053845408897895026480504404274887885385069603220801598038625823489769365139001189173219381178347080964553809513002741866826049867595510310498426304493531030090645669537074752976373462564353882939655600015910834396277521193024478667075764689971320497785649022090992826758759012482978327453135100794586790542032352632057460508878423965848445091202110080920137348562822313330530623296452558710888112516214592817515161799118593484726447457585908719650945787577828931965433474173071269636392510783460170997884379173732641915992463521083568843382933122388763306044525497073107386438829799836412571664269411691843086757423463833836477981038106049061852658629418415642009735472876612472395738873589846793673733259050520533934438665500275591499510607737233444091586961891221419950796264599184151215054940696524395517935605526994254330674415340130827315261815547292046611377376221870796696912091848850331450407514820962403242902930849334474664920501216958680243189458816547483606776596868603911785469987066527816162403650999756345477024260716017996378006919438518362956134471723158168470730778)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [769326433490071163854432202912535063095991023311271939,769311086206259728507501347187911297053905832788113412,10304702158945668765400359257487366,769318759312890390988069495433488427066858403288856583,769311086206259728507501347187909524959499058735233032,11463938844615613953982790240510278967238080523,302259497323739918826584076,232510008857630795804978487482758281305905401014990793715396645056313587349517,769330085950579705485685573993360567913368131573397519,6302370023039402306616082256022798342155516693470229313741,769332278203052038716826322515847835813026773821831374,236630168525242201011784164345737689365,93912052020434900951854825216906888854868002617622,93912141245193766557287453021435954323947192072471,93912051797206344776071630466199916882316437502232,51628721121309119647549473138250976200473768172901929460185369,769334107176379640043094122464332402660361587085555994,769333376336592111389429781283772558026897939592657179,93912854956152405468988228811044578574048045578524,93912854803705905088407797179452754444615886846237,769333376336428775853307730821310138215330690851158302,93911873603584276965399662100332720230159372007712,93910044702912564515155097971087697323744614955297,769317298212693699571207421324786250663068436127824162,769323144576054946359370206328688608157520843953682723,93910044702912564515155090715761676032111335979300,6302295194155437127244383080300063592038746203360188447013,51628868240879945933000805096892076302854748049439889311414566,22888972644714279336492586647792624866736147344015297819302862387545206677920902560039,51629088956158619022981316858571468151804216676831026545441064,93912854956152405468988228811044578574048045578537,769333375979731187552103195880462339721053980874520875,769326067802337060150512845113711223558130161935464748,93912854956152405468988228811044578574048045578541,51627813752233648534272809877462519129900635850087371923274031,93911873511027473162904400038294827008718418491696,51628868219923839330722320878498990407744144901348386560817457,51628917268765364495726080722118747463306233799459640626657586,93912854803705905088407797179452754444615886846260,6302316159763182863369145547688093569207755212957131487541,769324605319439714599742310166768021336143070097586486,769333376336357993797512528048517844812465140724414775,3464754697251205202489872679322431210754823120923099133311221893445949,190000548288287023251707744870846251941939201048195391273815763397510000933518818642213193,127823729156632907267179084508615866562032453243355706906222866821300996002839918115862860,2297879079482057541085809490253,769324239944030381874012759245561613423114374710835536,769333008953854367291521981355771706881161451180865875,124962604430918696984994641409408940372,25962128096456822802563099506817366,5709671412661667801437751461716731398862977415,93912810022543094817258433007443184132144332290440,93912765421052697756012149936007125224181076343178,28337333719231024773516,3464669121170502838566578738134477754025241710244454115711815953693072,51629088788523648864594530733286234741502228959212890064435608,6302196418201679695933451036163354836142512216774466910618,93912765421052697918281344794415566522178530982299,430395450176852902573914526,422945294488333194107248920207212029466127663924103628540141386144,18823967907037105192126463755958689,422945495355588726481033362956462392359459572424808621950178179505,769333374329269147858273505249852241816956998518061497,3464769497952982847332625309306663505008652704180847882787324410247621,51628623008655179436441614379836770938048945443637787551513030,575683305415258426505441677152925754550740909018504908406176931653696938694370763415207211353648516610545,15603927256252980844375790556818140152002259860616376337895670501829410888145921948156,104508741810503791307336846195320736863267328932351]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 6957912152187394908216466873837701212041924876603222580132090689570085069996040462560696351009769514259002543253736818582046917566721348679195909120887497739914226257666841696496431419762942095950591073000595546838654083365594088235577349783070355109726796107990234581904594788028183041830708217912599288291390672343127805903331837971072418758903854057621319997860834405385492903752624880129332748967539124754838305331848103480378300358782246976754675937130369634853285539552332684472974195801554507880394932064082034831826332466460705092590246593365754593592646024073540589812053631301826269653252275429469425039178243582652187902125567862451915706665135456345100861535302844588851296133955459886453314071649667172068532032688581069233953903243092598634001311425505461787803738580829371557624229547680560091827592345895182856988196064393535951666008428527331196566618697664579749227852104263387330006624082198343744124460983266331785121901749656048596748433170234154993004770222741035012251176754654840222600793359500436606257035146830370391164086323449625185300481391827318916920959281067791257260186947245203237461144686040580885468007243740896180944255058417324925144820025801683469129107585458458913606905275405771459281670855920681674189382536523156577424550745360816986517598280289522750039539629677030129991935270871937166881583296741187068307614577565082101466393107291011666819965737679453641339284394708973404016369948111887556738060018629334792167888129690669358223298721727420560097007827413327264194728846893988723316955039768681257738975229052273926373233605811587013114435921804936235888467318405434126952550302989977066254851118327420547440120849019756055669527083885530125595737482317824100097504299022146293382639187084350106447563378150555893523327976858311822158476553836028413857627524335068710554924876510915399732858828740367498619709491324056143814156265612489795823899625533059678574911452805413494833510634625195304500503020233014649789889469040477512771322498492416418233719579154177064065766451609705074076267304994301282968856935850081242804044083323479954558158262709436156256780465800161261375211063389155919920424324715196942483784402823327779438603952773079413418064982719047719748896187472940325748520900295211519099104996918899231194339571168260917117279917815497885718187698685188044249865590638141593608317819999707930145123706709131195569075150488411532050316437235304113615515528205206990129895133757865585478364289669247826787459534449923525856860355598166709367495450037172380049577443851852990328439232028950957229563661331858297651759998997151141900903682864682786377765709425352669054215553851102505202551887202404472622870309404488006729673312772429294433119235477653412670948700901360843140365210550477765863503995454131948998463931462289450983953873523194131931210400128782104638368044123604867950615272324155414485657745567993210155578482855295143515375556087350890079420216194652165210248341720685643463689604337012584616942735634913649351472645574401549274183992682203360053148830985138241524273024885602293850)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3464669121371492696739762499508582132895529457668746988831068891626033,769333374329269147858273505255896870915030144391592510,93912765491834753551214922728299789473004035258944,769311086206259728507501347154059602370597207269456548,190000304965569710097150270468944058325378513439740405386049275946662272811688818151045808,27585225991437224429773004887734961,2416735828297344158760883075762,769324239944030381874012759245561170791354986508073652,93912765421052697756012149936302345186954467097574,15603482563065540437888071840019135040844341751086489459085003913249013807224843975656,284125314881602108250831849,51627887312020706401599194097926801212928064348823076413553642,6899515830594629343484328013475064390895868074849210977029402200958049738912880738606307173322069755502214136,5068892918719617784209704687611867691990756904316202876526764559186943]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 891755104111719814180042884599468770581485213998281345439464682594762830827439930823941008022524888455731754155367797926987343487599397131606231738118096984562306476049008100047433393194169203676031887621401213703738014233889386529811548195833231380284739840438093763681409189711061324384722761922353438560232906249594748779717869042098604695135505733941318256702612794826166356657324613754643085080310698704202150904838244050154234614840949095667246167297528527453035880858932643170766356674107017413070462054425682963566145847393209747107081199290356682962271821776929614890790636576041699418043926819630601235685305769367176802294292596984957158980913075331185495606604243201184049756486871837205005489450353079941800038142063475218762206538684148356373654177127822562765596753946025487011303077789522099789830993288404333506336645352028707866682777622706833622319703458842865012511199148571017185602243973515789466372251987644310916211114210358892424816180710155733711881533422904540081245022106441832207849128595608775968398380892438300296905145990867155264594711189085474812778381243727854801564980466521987399789278993300053726785970575161692139325019082891666873308078872656211469238896931498947526381877331841602334880371020752720103580500194844550874937418157755528495935740852979199917589895839845930404440830236057113999338805720576696846299272187544842733786424101621572426624910157871901862386667931390889899843292956513003536658081396990532945161284612149229119639641517177675718990406844323989500529066693563621108764624559052135051624650604177676775300112745080581387252589874668235541257760205683623439103954390333565027184181198683207418813242187072419305469439416422218555105024422108186851831788920655422848102655993234274224842415674491356994725378077543355198214358420345004041804987433520421079584108596686187942746228975610279144328027089270194046522833428999758815837853984406313185402452675117939658349689759353917456409775008754250510072442728299679200340516581146057970271851862177329282522175968253902275371758373709247540751597605061512987843187975574035487690029579115767244422903964378302306170812063367216377620737084204581544958146076280098583164777559017554033970107619259118494039243507618196846029112525022151576125515207722866988708540597839942830119213088510007807261218441990646575512459565843493288529066604512045899901135300399706310324038593618289083006902452142003976054970905522573318575428231173133824628202966302654115848727720765262855392397221850348219860823330241815537957568285444654659613903736769903871249944272431031754835530347230238689609033681256104593842646084671367529052962894242709499695334932311426659749591057426724034045236307179615348666519812640951915311403752460763847793405376047242236)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93910044702912564515075850463989269591421573414181,93910044702912564515075850463988620967522115796418,93910044702912564515075850463988855260255855328758,51629064268596091359613699656441058880045822200693187988078079]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 22495362733456029557560309149412882162381378761247188505977361334058076701941745367510138757999762731420947505549324329511676308767110134614777535108656852101235449985737876265219918995397855494249350941487611310990248495944893734964696677548651343439425435553913982986608397657873159504052534401950847793376523813718678778099595628809777869001792226135333585354818129011053760558069718683847154368248535942701870813897856525343281155405802595629525103413784480076934457255229590929146652443915677995516912715622215105592173481212587584347213513621148997209858955852207934392065406601843559044045112947925459589809344003155786084746785018649733210560113131327758122283876813619968093448994100818737893979831930262575132705460971848544727238954458588601459381514237691931701918639024754014219069805330518233627132993974313552428959174113976340051158406940076551037698815406392239407304858554267809805697716298291394665465741823431379855041067317262677515940113365225761505537988022406969695537649206427315938078102214765761137540857624802656541110382489556278639203888374767562981468090185237895342781553071643437505740940067632132477872819474636703572832445984557706901805854224237302980845056517141036774769158518647957385752735510362337243102726207592128728401485595779840633946277878853796834073948996521890468689907355901918320756433060943360770821256888848870666232314077713498721153884719214660905548052265141574807507677049128329246726670940750232624908656768613589245460282385141898559027302457466035342858012018548526596468291376328678754371057181251313034717152608027883156070786972011415672928476361748013539116810990519942930310625355961420907276443860828517551349044111978381692657867116940242744715549394731329361018191863545361394391108961709050337197881089494321412772901021302499285294832513206029892569006545177990185831604757415614660038459814159261165852759387493449631442964849557030150150663647330276631484131465692846715654876281707879346346046459291085776347332857730664843264594573790074217692146769345517807718365836295022763809422862891173622412114541154552883680990385672217147968218853555111035966010617787627184914021180732848127674676537146562685410046158960673935173061973888123343268513329392581441314299650359311552523706804527679474628219245727833532978458206554614607288467923993923928639510121386583464145749283618749801051056648866966938900464114037355565803648570428887395311694330444729932347266603801861303669380412899696983971059453831369125593533406448899855951980945581780066439568670025165118775230308248015918339630172388771449839192264799646082629609584347036269492924526312406970203598511951054117544728119102355555297078081350077374623308505929116212136236512424192605613976)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [769324606479220029034600709457279858106326284359712370,422942081593164553709255239781914749014838192888806027631508340339,769333008953854367291521981354557911265373886661017204,93910044702912564515075848040676745492445739105910,37339633152170870554231,6302280236051777489460981242715614897038220815986609897087,6302322140226723041109451978767138538304960390884482104960,31436620939409270357641,93910044702912564515125380154818790876716738035340,769319124688299723713799046348651239205806020035362445,6302307177008521345520884783238590144602594542167182818967,93912631730919705576794630893390486949925748129547,769311086206259728507501347139545556397331350912515973,93910981361436815306160827078545187254471031537542,11463628503773506410531719731383660504668913556,232510008857630795804978487482758281311355901709781055885945613033018810482583,51629064268594995010372796999733839950636547633050004476936097,51628966248745313758619213703313334037643252902733881420300197,6302352080185540275024512340929208532915641598549127610278,6302358064669235931268045471728835338046261847822978793383,93912676218071903633519583793133548241975296409512,769311086384692913350687739234629596056932920293867433,93911516579321580041116223935783370527176985427882,769328259073533041857037878814485448927710600513208235,93912765421052697756012149936006638835421320331180,422944894078047947224056083359121897088020245851227570846779588525,769311086384692913350687729331109281791905119610355630,85080734143388031144791785526519054256,343793215757188692669841465217229619376596809897043201842236352942286090551217,769311086206259728507501347139545261231396379887419314,769311086206259728507501347157686379793425491914145715,769311086206259728507501347139545556523434339502145460,769311086206259728507501347139548803006254132732084149,769311086206259728507501347139544080459616278849241014,769311086206259728507501347157686380369965409054769079,769311086206259728507501347157686379829471881119154104,769311086206259728507501347139545556199142177760919481,769311086206259728507501347139550278565625047406133178,628634368489758616263267314567794196143483864368395177438974590907,510158040362631781228109533423664878595655247879639335668888158140,3464669121170502838566578738139922271165611909522122295305841440243645,510158040362631781228109533423663661066703630390725906859440259006,4314014399986432750794008373241761502707159202477779548935253685747647,4314014399986432750794008373241761502707476118755204505077053742399424,3464669121170502838566578738134475094838934866054460005666033341349825,3464669121170502838566578738139913627370189763260090927606346816470979,422933242330383647285959318619930311535118690776438160555877646276,628634368489758616263267314567794196143483864368215048847042559942,3464669121170502838566578738139923600393657201158496187874302761942983,3464669121170502838566578738139919612709669857291209907038978896084936,41525085236958682424759311940756391780642912881726482757466961344354631625,4314014399986432750794008373241761502707159200059928035806784902709194,3464669121170502838566578738139919613034337002439977053069061730746315,1904721992561711479234383769461748995588223290281347471948070318748035796171538380,127823729156632907267179084508615866562032453243355706906222866821300996146957305214975949,4314014399986432750794008373241761502707159202478369844745612391399374,769311086206259728507907114228270959222896091701985231,422933242354918542082490539490793717394473810750579466410042605520,3464669121170502838566578738139919612709551002956704430701226158735314,3464669121170502838566578738134477753619593570160691709342892428640211,628634369274411300790290391989368158342336364112583558702378008532,510158040362631781228109533423664391728632631267685074265608667093,769323143817802383696824106481941356431961873959894999,769323143817802383696824165917570942423530564505321440,3464723423825353318668648706661097175139476004848453725669005043449845,15603482563065540437899593987947908665816199249415866880687672261234500492567415898106,25074949455486241847004896215296220343542550923831493769100029332620468488960727629823]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 288937401202085917018837295279262307352162237642140055564737360568343698183049702688572677071236642215322108616033074728249339582694847491792376367270425496407073528392526275571629423761715778686897472727020198919715012786360577535173090247437681850915036554290915070689621658873521809161175764350952339759570255110421098690128999034027726134413023197408432147217462984255399659015263251485486384585551697772064185672205467616276365552387176705757583255710724798687703324383226546175482124038689600442445756485611783025256746547358705938074132844259313836234560449549036195236453762093193668439830367274608837378683800849679578793586111649599063736309466172398841734675416053241864120284424876460806058153881510393137930797601038225494826465279811682731662115836474912889893049847092727309196231337820456216341668074218919679753905274865845202927748373497201941241701031795754253492397395446898554093044791559274364416216982938705609315065345601956762197441167515224314691371512754158397026336388501358261237255043895650685851413859729949137181959359627713922076279963046033865694194526396711839165056658479471346437698067975783664244298588369791298909785068201812599284664721786968361080870824511029711537160208120315229111185305015849801824740475432389179708621719282101084515077022729055074951362437122316902768190966062359736381378422990276993966661483227099402230670044480609971820990828206827916761925857826961803502515528428704852118920706457804682748568386802204648449991597266652138900258443819551289859800262686443357637928604176321580236905814911149076865786754283574790751758567204051311923282946927903487408317318856480501321867536087700031234828329982011328239748316955904274081776637011442169668897963430259134930446048074496470506953868682858865227441639660054633371614208158954029947335125032409092070852787772660613687469471075459947538908022857673867600233156748544198453761449198073370602770989378283244565558691245764481237733645127297722580430164851226470986415701212010439657627016700417424229359292565596029626465842971361492658761148703069049457896023378224308827645763118417343254186266225928160053896789611966660531909907566245372138982006535676947571989364945286346273240197751287496037615090480791701113557598316710359113908178935896677167248599263461966959820869452411289305076899132056604018876868276633265131227203134729244655408007461113631189013304650334837978839189766280670571155747122225681860300801609356400102115428136931032476380785560867660495590475541607894191236448259027250274165214439034475901387027638485678904215926148306022270139854608721399056785861614641012009399534877158191309907817669507603690271741492191884648648542373791415708949069712604343359098597995693330893393873340341080362973127093859753762758303476651675263874237182690389668997096201531814542198374502053623152592005543998657636327013059548074933344428961021241403586371152561446685950311940499251553706205570158897278966558759090446609469552648143303617339492508000915023517119021197010017006853134637443114794809441160840361887429851868454836481740716437408)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1399368713839539356754360318772419495215536]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 433 s24 16384 (Replay.Compact.unpack 433 16384 6563150284015414053255131229622830742283284100327212060479319402121306025715012325739978250766689663585867022297318187168237839634387242694633513491493541515389082073557689070049232539554066242337245579371273029054984750547701630273299043744587801450175110873505515530951560264625790459117276581380571669074394368740109326546447927891666461642701794995262969439204897619437090953323751957210174059949739381586950058513401685642786454536160802694132640606703127301347349888219178626406382631331129481091961542706249222209711528985551939506547426518209574568518007263927995201064848382916735336773667275697980272594532226868125087164404792323832816297021244207869639141558392558399940377920740494369701025348356882827091375056157192857664870697868680014365474524696124518619806689988249353985719338915741796350116235219567302004042520738188338602322183017913816256969360432356362658904296146331388825542111231647416162970292632525631082297549472613433620058715013684614927871600423398904434980636444246018575643352738174937528077772061265796970318178153389262492911670693539712005514437657880309993811713021558010050214631705004297256528952832359507134574349105552580966488657657803961176940661384949125027353746640524814850764009501811497039336506287908207671391566463650011059760529854375474275214236352805818934436683623588640565770542359967637824122290539640430808597051499592788297185978214600326394651594626208589633412083496497853831783792179862462998077372102356557759440595803411408736938945961863853400313831442675715575513585951582459081798472727252394459548462914317544077260658981987299631667680624483066384238532243354590474645063574221282884703740524762760928926446617883953522550571565978039817738100058427339064185908935591351843674079795561044599506647880344420362361831299076108820459737240344023425085767654731644776199458795564489260388226441755183793442818606176181795559341677854839688922416928418813029788548063769384268994582565103623377731468838225111352321426081355490860666502452951700709398949812498662025041363893688969978821949041474738630576282475102690856678625563836425454823285624353592851514517604660483062619470121357254094382490597868019718469468698307740682110112237156143211227813387963840509023850648950466585548185392976913542633373410736856244325776797821687607092767878685860075564673372459159599655194427089138075784247492690685949573573800288329936956057585519680488691141549162635085)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853624426903710051595484439433485889415276504510737562992640 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16816
  rw [show get s25 16816 = 231584178474632390853624426903710051595484439433485889415276504510737562992640 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853624426903710051595484439433485889415276504510737562992640 : Nat).testBit i → i=40 ∨ i=45 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853624426903710051595484439433485889415276504510737562992640 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853624426903710051595484439433485889415276504510737562992640 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853624426903710051595484439433485889415276504510737562992640 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
