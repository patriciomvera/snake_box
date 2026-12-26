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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 37935634227203) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133852209157)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (leaf 112709673787525))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 44532435656717) (.fork (leaf 79724190736521) (leaf 97316511015053))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 83023128322179)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46730922074131))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (.fork (leaf 30238247673875) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47832447049751))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)) (.fork (leaf 118207768879251) (.fork (leaf 118208171548823) (leaf 118208171532435)))))) (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 85232590957988797898440714) (.fork (leaf 87421711769747) (leaf 102815008792731)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120407060603027) (leaf 120409073885339))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 1286173) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 103914654638235)) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 88521223348365) (.fork (leaf 103914654638229) (leaf 121506840682645)))))) (.fork (.fork (.fork (.fork (leaf 121506840682637) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 121508719730837))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (leaf 1302559) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)) (.fork (leaf 105014166282391) (.fork (leaf 122608365609119) (leaf 7010483411371519295630)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87046201075363972919820304) (.fork (leaf 88521357631641) (leaf 88521357631633)))))) (.fork (.fork (.fork (.fork (leaf 123705863954589) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 88521223381137))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 8265006124671624741008) (.fork (leaf 1335331) (leaf 21442960056323))))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 98417767637123)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528357404707) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229436549))) (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628540137507) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))))) (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 127004935774371)) (.fork (leaf 127005338443943) (leaf 8486322024707295297670))) (.fork (.fork (leaf 101716168335525) (leaf 101716705222823)) (.fork (leaf 128105521160359) (.fork (leaf 101716705222821) (leaf 101716168319113))))) (.fork (.fork (.fork (leaf 128105521160357) (leaf 128105521225897)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243))))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304007577771) (leaf 130303739125901)))))) (.fork (.fork (.fork (.fork (leaf 97318390243469) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026184060967) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 131403519221931)) (.fork (leaf 105015240155303) (leaf 105015105904807))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 35737416622097)))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 62126769446929)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) (.fork (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (.fork (leaf 1466419) (leaf 63225610002467))))) (.fork (.fork (.fork (leaf 63225610002451) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (.fork (leaf 101716973740197) (leaf 101716973740181)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 99517816152213)) (.fork (leaf 103916265447589) (leaf 103916265447573))) (.fork (.fork (leaf 101716973625493) (leaf 134702591025317)) (.fork (leaf 134702591025301) (.fork (leaf 134702859460773) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 66524816023577) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 1531963) (leaf 103916399583387))) (.fork (.fork (leaf 105015911276715) (leaf 105015911276699)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610987) (leaf 102816351084699)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 103916399665325) (leaf 103916399665309))) (.fork (.fork (leaf 139100906021045) (leaf 103916399599773)) (.fork (leaf 139100906021021) (.fork (leaf 103915996946589) (leaf 139100905971885)))))) (.fork (.fork (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 9371810785588483047582)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738222010417) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))))) (.fork (.fork (.fork (leaf 1613893) (leaf 42336097181701)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711))))) (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 74)))))) (.fork (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 51132727140427) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 114912724082885)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 62128917192777)))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 8855446076609906966728) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133264076869) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 117112149942421) (.fork (leaf 119311307415701) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 65427317907527)))))) (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769369)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 9150562459341049888920)) (.fork (leaf 9150593986187843141784) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 138003542139083)))))) (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (leaf 123709890977949))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (.fork (leaf 139103322218709) (leaf 123709890928797)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 1826911)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 9371954918370892693662)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332555800609))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 141302345490593) (leaf 141302345474265)) (.fork (leaf 141302345474257) (.fork (leaf 141302345474209) (leaf 141302345441489)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 8302034753247350751392)) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307497681061) (leaf 134706081079461)))))) (.fork (.fork (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 57731273252903) (leaf 61029808136231))))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 62129454243941)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136904835670185)) (.fork (leaf 61030211084363) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))))) (.fork (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 62129722712109) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 139104127639781) (.fork (leaf 139104127639725) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 140203907735787) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 131407411994799))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913457))) (.fork (.fork (leaf 62129856716849) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (leaf 132507192107185))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (.fork (leaf 141303419347177) (leaf 141303419347153)))))) (.fork (.fork (.fork (.fork (leaf 141303419347121) (leaf 141303419117745)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956299961)) (.fork (leaf 141303956185273) (.fork (leaf 141303956054201) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))) (.fork (.fork (leaf 141304224768221) (leaf 141304224719069)) (.fork (leaf 141304224653533) (.fork (leaf 141304224653501) (leaf 141304224522429)))))) (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985967) (leaf 141304358985919))))) (.fork (.fork (.fork (leaf 141304358953199) (leaf 141304358953151)) (.fork (leaf 141304358887615) (leaf 141304358756543))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 141304359002361)))))) (.fork (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304358969569) (leaf 141304358904033))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))))) (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (.fork (leaf 3326221) (leaf 3178773))))) (.fork (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3195163) (.fork (leaf 3244315) (leaf 3359007)))))) (.fork (.fork (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3326241))) (.fork (.fork (leaf 3359011) (leaf 3178789)) (.fork (leaf 3211559) (.fork (leaf 3326247) (leaf 3309867))))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3522861))) (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3522871) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3227973) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3457353)))))) (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3359063))))) (.fork (.fork (.fork (leaf 3424599) (leaf 3490135)) (.fork (leaf 3178841) (leaf 3277149))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3375457)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3441003) (leaf 3457387))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))) (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 9664782352))))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12885426183)))))) (.fork (.fork (.fork (.fork (leaf 12886007872) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012))))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (.fork (leaf 16643981323) (leaf 16644137080)))))) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664323600))))) (.fork (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 105563317338136)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 95668115193886))))) (.fork (.fork (.fork (leaf 100066161770526) (leaf 105563719991326)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (.fork (leaf 136350046027806) (leaf 138549069316126)))))) (.fork (.fork (.fork (.fork (leaf 139648580960286) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 125356003328046) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 105565330604086)) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (.fork (leaf 136351656640566) (leaf 138550679928886)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139650191573046) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696))))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615)))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 5, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 5] (by decide)),⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 9, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [16, 26, 50] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 1 [24, 27, 17] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [27, 17, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 9, 57] (by decide)),⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 24, 20] (by decide)),(m.upC 28 1 [30, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [30, 20, 60] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 45] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 15 5 (by decide))⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 42 2 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 45 3 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 52 2 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 31 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,151735020720144,46182978195473,81367350284306,151736094461971,151742536912916,327691245096981,433244361363478,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,332092513292319,340888606314528,464033908625442,340889143185443,464034445496356,464035519238181,85771840229414,94567933251623,94568470122536,376077273894953,376077810765866,393671070552107,499224186818604,19596021805,23354118190,27649085487,55572729905,57720213554,62015180851,53959954484,57720410165,62015377462,62015639607,57718050872,62013018169,178140481753147,160547220000828,195734815412285,230921334984766,230917037920319,459649822396480,477242008440897,442056560644163,512430675628100,477242006474821,398961164933269543421546567,55572861000,58794086473,63089053770,55033827403,58794152012,63089119309,63089512526,63086891087,34536232497912903700561,204530908565586,169343313154131,239718501879892,204529832726613,459650896138326,486039175204951,521223547293784,450852653797465,521227842523226,486039173369947,521223545458780,21745864798,25503961184,29798928482,21206896740,56109797478,59867893864,64162861162,55570829420,32174977212080062009453,208931102888046,195736424386671,261709271634032,208930563919985,477245766996082,543217001664627,477245765030004,543218612277365,490439904563318,208932176760951,204533591281784,208931637792889,490441517404282,552014168559739,486042931925116,490440980271229,34536448719079703908478,230925091967103,244119231500416,525629111111809,512434432610435,525628574109828,543222907768965,525628572143750,244120844341383,525630184984712,552018464051337,521231599505546,525629647851659,552019000922252,525629646016653,516831405510798,552017925083279,31947657360,33021399185,31410196626,31409672339,31408623764,33021464725,31947067542,31946543255,31945494680,33020809369,33020285082,33019236507,26577834140,26576785565,22281818270,66311590047,67385331872,65774129313,65773605026,65772556451,67385397412,66311000229,66310475942,66309427367,67384742056,67384217769,67383169194,60941766827,60940718252,56645750957,302267762492004626020765870,274910391472303,266113224183984,266113223659697,274909317206194,274909316681907,274909315633332,257312835670197,556419732115638,547622564827319,547622564303032,547622563254457,556418657849530,556418657325243,556418656276668,538822176313533,538822175264958,538817880297663,279308438048960,266113761120449,266113760596162,266113759547587,279307900653764,279307900129477,279307899080902,261711418069191,261707123101896,560817778692297,547623101763786,547623101239499,560817241297100,560817240772813,279309511921870,274910928015567,274910927491280,279308974526673,279308974002386,560818852565203,556420268658900,556420268134613,556420267086038,560818315170007,560818314645720,560818313597145,552017925607642,552013630640347,218839483159155665702949086,4107749085576597728,25962752060549764190518612958613730,2317670402008590994683928187109,3723878398533908715133967536359,275657520292919820109484264,33946116849130403926251,2416744296976998144255940923629,2416744297419774144179768430830,295012731564574974149791984,2416686261896018120986900336881,2505885644570463920013420826866,162181069680248262223061613017412342008,2525699939344351588941450088698,305884946454854524398768380,25962752079892577304352679485509886,275661800586142430563799295,295005647204103767823323394,251482546378130106297258249,25962752021863695240977312612389130,311907879299243541086212364,23909610725211147211021,2416152847,4026765585,6174249234,10469216531,36780085525,38390698263,40538181913,44833149211,3490025757,4026896671,7248122145,11543089443,37853958437,38390829351,41612054825,45907022123,120959970414892,120959969890605,411265941475630,398071264547119,398071264022832,411265404080433,411265403556146,391706724319651455163306291,31289353326164871090484,33650536567599693697333,394124871286943072905269558,33945864629959086248247,191337842970936,200133935993145,186939257491770,472847183614267,481643276636476,468448598135101,481643813507390,472846644646207,481642737668416,226526510551361,235322603573570,222127925072195,508035851194692,516831944216901,503637265715526,25962752060549764190503219527389512,2525699939344351588937154498889,2525699939344351588937154597194,26714110299565811962189,19797493853822893690613033678803278,2476177510334501902959153615183,37635807919851809476945,305892768649057683332469075,257527913381994995692802389,2079954478262363281442927645020,2079965361398734984301899256157,276870726549865660946780513,168165922263664725784716202019819033019,110876398013,20203726429766389912307142815322563,295012141304800008190693828,114094936517,29856974723800339790458176694391238,27599554015103870439880,461828554846805744978694602,2476177510334555939557612818891,494455678061052546466845133,2525699944067294602927847412175,115708039632,3644784427818549221701916824017,2367220645020199975997378335186,295012731600610359648588244,2060145022143449308805405741525,2476152119350389026202514690518,2476152119350389026210031047127,2139382855178826834701491671512,116243075546,3733781910583041524623104545244,301056917940763964056211934,2416744296976998214624686019040,3793203039553154290014651683297,461828554846805749273661923,295010370147117758516138469,19797493857452180194914308276294119,19797493857452180284986300823704042,33650536567599694778859,3268312835528038054057002471917,102823137775,110339461616,116242747889,102286266866,113023685107,110874038772,101210362357,30550979072081988686328,102284431865,3773395991840173693419877044730,696981374102783336584288512231770890441211,2525669716493522697844599230972,30551231273664879989247]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8273957254167650867422138488552895699544608259555721328086602937600193412598473387722935020854606970409514991678231016482720126943571750514565671081691416709170423767152549578887194460885486203914664404843528690947612496283251876861218887090768597492057752775132348670744540874837088119051443551434185576402999314969982267472499914456536275435015979045488741625480197012603306956030112456780778583879263962763550358481578112559843075975521536926977899234572297474661297272189009438415658488082179874448698862855645969816472348495921812018660795062389320540245969472168171576338323578538810229261098784933119282082902791101194200874258901659230270018575996041504745589887902295415549911977038072732092528191969303519449411316690455014025182480452559547445708525368045516460581187348060520472006977997317144762042349684303147676269448177092937349403260017129988088788750332010313936840433778295911402989173213772245357587883726490485970478703280944477994136427814265026583825955870698642353238350848121483901291124882067741058340173443233368898788181179254212762147298437199322188284830045236871662465123930003909610333799210405160181978106455616629336132807649456243301947148932584384654431971208965391741885552548400640386631313077994064536331713947230074177208371277065397826515196133250795226980944155719349380749702231838910623961171161519823100114827131745355099302302392558471084503223652067911003126879251628395717792315400393111840234541013457291919250181968177343541035130130534027479330929921115968462067528600127491617060555686257427503536843333705246069483804859587777195953044168746782146493929165044341660897653538441132544446894519993691693999125625149631805816770795751279208651463958154072227058232602447066473430646340594778795202734976657466412237099678957619175736071323658835147174462891770866640369483324172759489384412519550444543743096074412509445243381114428363740962265033605860287579982108364084032035447243390063326936137113072953944562406233570187639602397522068380857923845401258541702938502913272023015171138594986410767014485986527265164946557459282308040062013479568627804507186316326722741580301212206563580176922451944118812205768963850645146976579597803017394916035689262171495398768438803398938656069729708425625908899284436289856569553532421238031726428161436513419115788573745437941128048131617320056618508809332965107246691430895672627030599727979492714016679624598934240334318157045190952958716067313563221319750375286611349254364726598452471358949911325938124862503675463996292083223886282714684086118262960201132128655924937623653627953089343591377260127048214698958436507050018095331518274531190634520222861722477989753467957674481579498252199207248759120561570381266865845475983759481817481286503379926011068481183417513081864110544497934479599875700386600106691376908211987904421732187228355318517665233582484699551585400934507292827388065248152642496623951484995725586590797576018638275240966855405579750008098006939734980893072440550838645404352127024508700578377272164276546903422685238026537501144879578354801103673527976997905257293052885600693840498759518286717419796054215553501711636040370720004753275197535169912296458861559680232695440812761373706075429807487119745674653325910291110657044623467932120257650206928596810150032586994172555630524353977060670106741461369132994078039344659291380955325033526293848463817785928757453025258985342661249104539127842670464906444015093427099534776158534693921543974088703321250826543757957151235345094054670319839580073642086154782595668626817015838195803473596065603594988597149511930867890350961157116439536419204671138748786370658981765046725541068494626782353157727364450538373511730704383952636096935194801772627804520816121692463171841981002367067908681273289096985163570077803306821835890503074484320427261773934434977387132554038008106235059414785725305668922234321421458922902532642789855879730252849021221540629771604438139154464243903760451344322732959680747336627392756914831774710737130389755004678062247957152087349503248325640752669747682241665706849514844890825691201145786728853381548352043484066145021330456578)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [113021522432,1862087914042038434918423728643,478750269027835068952154628,3723878398533872666537954611719,3819501137640591881,3070237586602510439716137669130,696981373615926277934134157719443315626507,267200943162201960253231629,20690286317517151568057198860341775,2198811231504886504404969624080,113022505489,27747218134252147839507,3783299521305122794240196153876,8600633083084023788327799076557340,470277161668759962972721693,67797605706495997883648211980384342561,3070244840157428127491185906210,3773371812585659403319760785956,278084965914610986563867173,3723877189608053071708579172903,102823268904,461828407236833154376340009,111948763690,111950074411,3783299521305122734857978090030,2416724951802412891149093212719,3525801946881099906468214346288,3525797111177821447951515521585,114095002162,284125610047548079492993589,3723878399419406515654096589366,2357267556681259363553881133623,1881880445346907620353327534648,32616672055589132177979,101211345468,3179184781543543384335481311807,297430878405763610013012544,696981374102783336584288512231770889916994,302266581756288516842918467,555392668548685884668290331002590109766213,2476152119350389026202514788942,75729922594317519256485578309858745209281148339661022053995098,101212263003,3070237586602492414317411734110,29856974740725743986936139547644511,30830530399284500837764638853993057,25151356598886822673028006196384355,308312391481982579375968870,86177976941,70456386216624323759461067773664432753,115170382450,461828554846790351815905913,30992789678531565930457468298039931,3773371812585659403319759999614,479948568225676996370371200,4288379048182891887777912722051,3733781910583041524623105069700,101210690188,2198847505330871796140124148365,479958604479581744309408399,400169500385016218778800784,70457359891139638563532955323616924307,110873776788,301055737186998254549373590,115168023191,3733781910583005487027845075608,696982703574227489305465605738508566008473,30830530399284500837764636974944923,3783299521304960605267365434013,455783925748717205942375071,114097164960,4209150892753042071183292895905,4594210436187886245,2047375332365407694500056957029573159162534,2545513032866859723422497837736,691534197451419366315262964140858274222763,195868859424670205243167404,168164137183839846872952371244856054453,227305210955793596409877174,3723877189608053071699988222647,101209379512,2050247543801734951176386679482,276871759909884336914338492,276870283918123871910335165,295012141268698634814329534,3723878398533908688737902826176,268405146651490075718423233,3763492480676610742045980365506,2050258427823658535146222457546,3783299521305122734856098255564,3783299521305122776637540635343,3783299521305122741453168022224,2416716485631858346873209131729,28558900509164714133691707108659922,2050247543801734959974629413588,3733773447659456241663342318293,30506011840789780536692826153063126,30506011840789780536677421714019032,4169528341487910098427834045145,3367345621852282965716307153626,25962752021863695313052498836361948,3179172683282165060019737006814,250275982030031238493868773,102821303014,696982703330828645146361929322973008728810,250273177998804856796091117,36749283285420354081522,3783299521305122770042350048000,2466271570988042082564615312129,31289353326164871648002,2337511298759113074572677255944,30551069137479882511116,213351479155282403686396023352931914614,1742383309311333127247461237798951189910409,2159226169780465677906051928970,22717170333585490824875045145940880,22717170344465971189690463112795025,92083836705833463152578202543004981835040267080654,26043881727986117841469447912264659,2050260844347294320652125508565,14273604069880145037602898262180969816582525917,14273604069880144988055070446222393107166270434,116929364529567116130155161250396601138336771871716,23070957041133561460795712240785181372325238280125768367794945890182094475166540534771,22828731092918620858739903340187647586827891374731812015210160744513075525820120601599]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 17828380029569377347904861645642779398845892446392995515580760405649429322096810545780771303712088580187493230008483289677034883214393716507907218559889398720765741174233100846093152791756206312592678981088763723117499222736108678094194161497116251612892757094556747427671717710968623963387096442268094496279500535446729529829494666232833802778557335195089574125307749727893347095804182965502691595596966812001403283101862042064297610879683599966188043813119220480044288706846720501585687128063612131818336320361482320089601340068806735537003881217431593444687547529214606484014021855112275801465698582805107205351772506461077552993235499716154999202027587797839523013393951422033774981307073215890815575733185833302252020847200745564515973725385389256575563204553267663436410929353051522308215638120620567140006729712492912006797281923260222366591381954352679647455615249217780799246868609479208174383070785974893669070592162907444139322398290569875590656586937513568162956337773635451246524820953799656518863211418057152806406725952802127388685681687513756456732092037450073940038143504133053803986051309753610685792293576436514567300815224076908965792997307138807978465093860988563721387330423387000614974765818920683958320802973865737986847466264916038379909849001786373785812626739308119436570797597267526720795544131864006413835617345086835646102632316929353707266872587683395328874964904604491026459304657810115449756155653915920703391778733570434134430304712090843743652478907107032008821931041547236172152292625395661574095687675378982295917346746580648302899574908683696960851723181480224773573955701502308353938575752968579162952877541429274167401302716344575696277988177644036524440959302914883853775220575617064795900255147864342620281501463272787339381585993581662948785533604106126779045935835357660619827576826426105503350279602999885845435643982376650684549348229481840151521451190730380203342941984236192567511525745519254459542574663865384863393057678006695297340317040827665903230376381925268701585837201741020480121293987880983872023984046954017522259896121406982306972017715927760058493770603667495285199465670195108878536560310294381740795214278781604737192602855043877132707607563430811388034504009434600787802156657004270587886252776623464295752081548552713221918081969100613339641366260245682740252717990366465338442682017887636832474559178763523354953049685998779373525109237583206050781125032222407494893689744321248685102791594191840844106101257884142195586501973909344950856152731605982432027079920105525184425486440567004701038962336867728111479621167546702369438222573264020777842885424930492653054871264795914452454488986197990971724257112986909521542442911762742950429574508810410313806981452606024663567377632651559508054898347114769861884252484222243293618127686153878193334145938798386142324009231077387392340165223389464894820966861718999655697243103352078695323314714028612696774119770593046712019743917643588223759496375607009827693175539660372651540894069954618114490483943140491115071359687113886325206175664385462245620236878669878519533248169077022294502251217200667289219789373301586962765511695804412874409783850751094985038657163126808945335219029862593833177852466176582420534642948582960910297381451528383804218760090993218506774359698286196219318355622017567292977979342)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30506011840789780536712618435154968,25962752096817538850997489246409755,111947453600,3179160593728676871368181159074,3723985993964926174641589589155,11463955188138841825126790831016996046911214817,374776154674522877107836131,30551267350815982982373,127895220370994013727906730510039206600894300591336,257527913670278155382723819,295010370093037178250171628,2079965361398698948907810526445,1361285003911588821755758642704702082323694,93910713752495762572337023668617943849462396261615,1383073708244919693518825412262765475566836,3723878398533818651929728488737,11463710174865043083335342852774122220649092394,113020540208,110873253169,86177191218,305885979634672033417991475,769316567060439842474714162873065307062430771990402406,93910713752494432938683128649925429087574911522153,3793203032468739777818263033200,302259497341767517918795125,769316567060439842474714162874276004562233159149065592,93910713752494432938683133487548069746455470314887,302259202175810550217938313,6302331117500530346180627044970569903594870548525307303342,93912051878877436312744424416143052165454671287729,109799773618,51628500355135113806766540535413951336542212878699588192998841,2416709232076886589510595155388,305892030166741407243736522,461828554846790343225611724,1904777181024372783534168776555536252524257690652110188365663367841295437013620219,18421662453541054283430515543747997279894836735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4736667253572235430456350532725675728161270365601126857503193033803397485112231807631719190674096984335373778230072850421496315365896657476317835724857503602285438631189189879301756539973394084792335385084320938008828462367686560757216042110533915214442252543493692432309964463794164687468108781535776781815392153570106389860122185022322424796852250514680326999939060583997559552992258298533905786409768988229256138004039604199290418036941086123857416522334513794066122113971256521974434291754824431501509707161256678502296518528887759994020482104213307457290119699274853830816231029994934188333089580217673509756927975341250517272855990449307045450949339435408044038988630227386112955312787948379045596867945649743202696072847452787691825631181000287990141793557165519614735892979242880658631586888281236132581973021511081478052057546988651422348873289923812474212236213711883450535367275799580884173814385841234925102297424209291779807214432110328619629050299254674293870341536693043080710079682099342443261079532174889611089469639391050304776188553120545218884528867958928122255244581992572589065039218877652561249238417529762713802860964937615959084671459192558461681842924054561381067029846304066829831729175305568067331314779287304554744580693566200227203872670803134469644129734257171383732409655192805551860100416260890971653199419301898405221211049269741915425671677466227449616657006157491409031039774368980583273182574731122390173318048164561190720935723694486001107514558614482786288008485230082987024785865062015237714628759772883123135289754638594819734394642972600608013424605007128380474053384992445993031534130956243637322285537828418313073845859204484677813749164423247456369498322479151999989862291559373273156305564646085651358096693221949795080728093575238722272631752148667611442805648113888669801910932092706700353756031169327678905695589780281152414927340101848863453688603845802467512941757150270100833467432968237901379257494962776022752704175792060196156737139805993275556145772027582230559086691872331698332951301429525791683982385587080340407064721402393363463532858537469121106481871239812538792869047381198105598115814155637703321983860246227109381554102901655267874730025289847124590027412833523596213580255948745851546019775926308597648514508138048305400124635388772155012161492646130492615255197464486466503960942875966009776167567438513005676767813545238896773301904035163351832271928304690940205443269470506428954835502455086347935880441216071556287327402689259990288702877098485103460558557381165742319087905456809923398012669178899246649087095437957575070845319326312532792800243609718338564974266344346343900270879230871625153336241994910443351869587906314145713126150407712807699195804871495813626472237229406143403182257120767459051086826041032660018545523150062032488749882219390457901531315348260176882655589874725671666905058091366610294925170658796206716830124614103365491789649951537799817442992333514080556)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416716485041508486718147040832,29856974723799011120428926998320706,37339633152170875229764,3179184781248341435964895008325,19148902413385763214680613261284982,3733781910583041515824864040567,4288379048182891878979671692921,116241766043,295005647150034184015812253,1399378683455205454508708844332774294197996,3080149569840360739476367480557,25962752021863695313052503131985646,85080896313544063617944993504364599024,305895129976429694563030770,305893801864919384413312756,3819512132756870901,34831632655246777521911,111949289208,156867484428278604078075700368811661052,454574557099129818909021951,51629088965129314913252422734408369260625843690806484433016582,285340734711801393967175432,696981374102783355927101626065837685217034,83086648750900355681845256572353124108,374784271350003903954097934,2198811229143649199982066997008,301057360662648111433389841,30830530401702795198825277953578770,3723878399124258614864468776725,3783299521305122770042350180118,32470161148251430590232,99063207705,696973397761173752458366480077895551162139,30992789678531565876407676504610588,84415795448678549124518348053125011230,454574999821002989960435488,37192743583977506772773,26043881735241000870702729293338412,85080896283817780883480220993607145261,11330128950169420149906244120977724748571055919,30992789678531565930450872033056560,164841148185308651430645697692759463731,5709682307680071592390374242083761383137515316,116241962805,101209577270,3723878398533872701733869459255,29938104371886057809117016161916734,3763492480381354750475570648897,85080734054267234404707669726008055626,250569863037254002317940862994978314064,114096772945,302259497323739922316564307,11240621032510012566249977814518623605307152213,232140618113349487755761494,85080896432399606458927044153314350939,26043881735240558347007742719268702,166172891318783489594643439000368781154,769333376202711416948055752218742452479000247335819107,23909826915584906827621,28337117550869238257511,90623762512198573748867718611914859563420941948796,6204284335266659805678828422940130045916198736426242611080,4576057476125529996,29856974733472189105270564448540557,127895220419994674564521869248765150071068923041678,2545476756236518946122540259216,168166733312460863403999149590789298065,2505817944724565465595264997270,305885389230740095793469335,11062411089518284028800508023907549872403715999,30507002266568192810809319411685281,33649779844097590302627,85080409535713575534610490663407589285,36601258895891119216551,26861378024972473800617,90623762512191925986137552489836137200454439409582,85080409377202842203191129046980007866,20284846164662158320711406885869501,51629138010985723564023191172739762281459052859331287870511054,227993285987820183446427186359433931829737019289620423048844811272137928054779,46773628239746971983053137051453432216227481950207]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3249723514514199143172902467364404390876367222211513374366761677953185961368959588675930661334352451632491464751441688992034583937358001180540867558116427378855494806857636574823985421413315330216638794850490836617521471276431076933349383318981247910099653197629998437608828149582900100863544052241300288560920733342649090164828640564488804819503870731098264171811566373239609278163488873174623824372086080946444384786097981153927592749890979168306658945184480411998889250129394037899817702430933592873697638910510816887881606492109873008063134042360420453304014253648296054322123223914597009700762102238976576805749548217165177901917980573957843073092204946040433665076470835534828752797947815650217872827820682822366954749944697191296438585766283480720397241810720528339797524778035573598292540672528113124430401853541573799359776130556200204434314707353529955426853805234583412234633749434816370135897320388003780697197002205200599008454769884795292017669927922146886527714313434955949966769114961693113256157731353696296267816725352889491968657761034250061716965743555390525515743094367039908705930010982537627343518951799496152786019535989712626518115757621825747110101791844767562949308825016790959413970772414826428731498800623776895550713982520058358081644035906868247352253365516169899090649138262931284026889873316253663106919274552285274845033398679380277554810880940920118682857410908612358565132974040398359974886179616175586808029725831894295937959540926953430216506499537298164907101458043134165398502757756797908799894818321809546238856459341872456990850633158374135775929864651835974591437099566982632305828748990984735814897896283193038687175225294553041621490546763113663755018981117988612134727190466020982653952283049558760769758099195239017871784126629842131763827773059238254746968111351875469574267466323122724682071547365617747852838998796096310288285854276507882351289541566016868088816550312054350567489118834636316548089093351267199053943037857486762941300539218218894604858823138090897909038987648286592729868166382527366988135376960859100113383866155435130225938815608006596125829997694750180756202634321032166791601688464268155456881597806444004307505873565359604778908969277099513958954998283181767888214381827036241736118318974560511021139857815715568116390350798252883930477303595572502782186557520641489881996606737636178763507337867307779505218059706152823269165847289874232100410152997097970784735769574823926647642629993379715539191257076243831453366210416813158780853643701457427485643395744349265432752011065093509885084649999772414285754190399763294778828331518746137190403056953094702850748828155647354659212695661861810362983838128419385554546387788978721830968486825605131730504298082133588824222064972722318287808598847181626195637425178527020988842263375776955316401018186412032131866820130181387990403167870385835916461745132565155041678439141646738979447653690019665081745532648289966995380382993506119710941135040702566279848311943790984767959485690756284332243206516008261322252763668488157820276063641088012453615911144170373072816816)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696981374021574437365432458743059357407233,422944492196420292747229790161485080867178650036039894295935096958,23909718829193849739395,37339633152170874214539,2476109802223759500190170060940,2505820363166608626787749042334,305885979580635431469422753,66504747810155961954767683172923370515286237092003,422945295689962364049736518854391067716048350898598219471971064001,11330150730903740458367667156086501147698731214,92816594787543500981052665224506872873153886918866,37487062721259958671572,760353544499719711524209449820328159315609623358052583,2545476756826886822871376992489,11330150730903740161253593622733782159062964460,11463808173528260312116496882930177430578731246,220050178208687569570339058,92816594787550148581474041754013392623481943726323,232516193550369883364291670419788381107695503579658867016266028915235241761120,15603897610769449706369247883234210207968361995066675502164849839434261378681273751970,127827129227423331552568526723447017985711423192996493668427521347567993846272354443237887]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 692160328274186238465394861071900749568484878616532439197687544054622025574828675193174874674738377549274699773175883853009993512750669139213390139101059203368033742339181062314216501407235352363744029253806931961019385423640827091357361321933366839674819512392860349272345432886955964381494057463664624229146616246414530952390322610357863311438591551478310742527485334980448397787775079426076426435840027562933085041563430457068518445892812040950700935685249337014511483197366108660005015731427785053645893465738354362703626588346503504513200516972570310445833562884364440789516986526842988225690927391000781898321982703736753789015709036809567727947137967989094735544372878465702589997544374375020917715488478299838615069728633327197495962719335015510079622537641544853641292185337840343157716250400578588132552590480735099059629812285295377961330123641744255208927472321946530221203887011354152509044382448034384110006734785015247050735688669475629864078940245447626360528449492110526907992081571743774901019503990301608176838642556960035337427520097241352861647200725042587524242385038226400547890636408148369801366440616824567922147508657502088671897706101345919213762650288740257577677420923203739150645481671010140149169624182208211054199762249979905659581296245615022548806712735278058100631031367013765587566968324692675139625894816575976391369720756798489191293064357174054486822905267881203343741489199441023441131710589647488231217264332331832053320055734585194513962552747711286695384280104662459007985681480152291402585368702816892202338829521137061575506873936485497936509574846533497087211345339271010983290464762358825110407211603095818100404088460738796217463854995311798216269255864627848684823494501632957452459652349970797164708373631347794103344975622539098159193938565706823888835342389935208628796357733541508088091495677684160262535046420878989603492022977059945870385509337876339660868010877207433247918435331237509025285737410259674600460339927308772518497199637727150847735995203131745780617237593204129620569419782059270631016152102980564919118737646237456476355071460312608245625235680051626976761545983963429810721525258261060993653295252140674943308827169978620690721642065282921853889406011666282434165477084491198591785164793881918823949741617355086593673697258966648153641608624034164140458313816869940545733099208045801141955414769535412375628938140931809734747885945916029002675977014116602048353729779371734044601041876162754870945960799724105650723579709018718129875400046821506668576177944624427588884518159921550463645256193222485473686699337190782858157329657745999879818812443908317783813350590828279518107929944673703087582830818501901047864564457884702185476094113308345786610287943659600687073847549338291763447820768981742174679185215713435611189671682220571290699032460838826123804583322221189802596121898619973206668121117469707856)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [33059484033738884520514,257528946796050265823353417,20608988302330026630411814737287754,4540129834176256588,23909772878986988362317,32321614270791040506447,6302382012835422047366439647278771216403823605562094295666,85080734133492973311210014730942716637,232139437269527187454073566,256314707179050564649097951,2179001774795568617424694123232,1399390646182648963881408310904562674506582,83086648750900355681845256565642009433,696970071039894946381681397786508253993822,769331549548514310962987266008621003969692428259466148,25962752079892577412450068075027365,769333376425560974591635020614661899323466998175144889,37191554706249825000395,102822353869,307094019379952799304162255,3763492480676610709047746141136,769333741800970307317364571535870078394221912158280685,37486702611429177891823,470287197922664710911761393,2297879079482201671667853499378,38332839204083066197778016390547433707672073814148984121782339599575222046647882197892059213497217475103452765183]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1134627544754338918216627290254942482003596556740503148303832914299038350651694774588766309414166899675825442223244801612408101678714610579412135102996893464203254624861127690907066617121854994343038116471852587370502532535610058871636026727270706789571720691184708841588788437622825038860484585105027947060267835366170408309466399178669734791223628106876614047779701276896121537616503281666870928904662023566521373748746459390972177726584113299283102460432757265199587717964846637303532458696625164618851001480706957584697230990110532551989328080180556552241795812691689299477717608368827862998007166308438468427707171334484554139322384012454494099056713282342177019573978376200212808131705390386811583968274873264816263640494931844289198561784007196738305145190235582550700780035177578469522508492953851995127946900901530362968682415987932754329438428047015279852327380712339392548448765929588259767585569254260320630615849831159159706964152419360820992334681725308207484775296161299780995967038849870159126824252370578352891769313343481546934536486114209438525453507213902954509414033724121300206417776414147304469944079894562589666585630433976427662638240194268362285885804126552044117918072878339949632216040317992320353411335817907063370947681405191403722244333141118579051655471678455933952812990259563853225898432821992850046065649862610990726741659193904537950877564144475327967365379184747661245700612329169903325032483336788705115963060171430143754363424235521051179208134814850434943944350719057562409691044323538443899444228170142658707345982298446706693750442839246696422191838663129046224534298540147501924164009054327657349365259033582724837986534109577177051767012353911465544686627575716768570999921335098407189366707123896016838775907685395385600628128420575197315065159710137013000632489224330367314859774896605608422865698303532405885037597388579607605127357480133783420835922419591913885283252399887399545839152789917071357098980731583367625256207641023057383485277174349643047803667401114255263999520035643214949508368601263256843694425972238968106945414549000657786419057376307215499033848455558990529782556842833228361146144199733561377181728704175794678904411842698204105171203141042380147660057449910156947689376555298926795141319865083193392137341455677619635293743283931897848657964054637263976990721181874628715881679098433391045458007985668340728836332901834350231031006799618124236176128445656765391016190898801178094884853996683313574236559911753150024878165939498323616702834349437470478095309404194030426778327604739600292496628952253104984417397424830512443363143400958054898557610109633798577298702838189587535304644497995075235911369071316351539010646277953769041568659290851315525731630497904386853583849305470736232743966806627047634648702025120040910417896067748719068353607236374910323754239910174616084803058633991313848961758118798095475598206073671923635436731311452068205244030335617460015128672278152980)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [93912141000187138898564186937076172861743167872050,459410703171527897864084532,2505892906980809658449489992759,276872350151616307126082617,85080896402675740690495679971961871419,680637185043761743939122031412482794527804,33060384698677232180286,30507259758095331026126583596063807,2416724951802412891149093477442,5709671416650001142840272022768066078206073923,374785156793719442012576837,3783299521305122770040470346822,6302382007354300410763902662123741165756873371980033072200,6302382013201020692849480467196942234773505804512995482697,6302382013201020692824224729579317948624672497669768649802,6302382013201020671046153246639256286968697622036603116619,6302382012835422254261442210856919721606900383507560176716,769334107533235122686025620417363791841261604245511245,769324971676152621439765720045801909077596895272410190,6302340103178730383810011678954950919031906576148087610447,6302367044866180435254934189827043453249642604818668624976,6302382007354300432556596058715147787316519019306169048145,6302367043769518983927474395483867556059893060492284304467,3763492480381408751883483225173,33945288098829181197398,34535439789602838223959,31584104822205959609432,31584104809011551476825,30108185121534821669978,31584104822205691010139,232141652103999660541090908,36159672105764133968991,31436639013189729229920,6302379024063637074371633634571334138259990673912413723745,285340291935891636538874979,340930363831955191593770084,360275538129070279925767269,336094069753274360757034086,324003335781555780356021351,355439244338615427194231912,423142632912737698656754793,423138205676134613663030378,51628990873447925026558578956737945209591935844998199373110380,285340291935918021595536493,308303831273901293110205550,308308554216915279507528815,272040779628476411782601840,308303831273901288814713969,253902021312832249476521074,305885389230775280165756019,253902021276796855387790452,3763492480381408787059264887925,2773092083064675681564833225846,3723878398533872686328894495863,3723878398533908730530352503928,67796956609947007405797159546214554745,493256788495342665231178874,493257378863210619048631419,4159626037183951283645597424764,4090272371908672979719595072638,4090296556919147956344774663296,4209121874843481996410426236034,4209143638755366494641562393732,115168222341,4248752881947676631531862563975,113023032456,4169524719433412293938318613642,105504414859,475112864947218479671549069,475123491568991181428038799,106579532944,484794307758040261008235666,484794898125908214825688212,489630601404366731524512918,109799578775,109799251096,109798923417,769326433356217692002411848924582027516725255906696346,769326433356217692002411848924582027516707663720651931,769326433356217692002411848924582027516676877395074204,769326433356217692002411848924582027624816045010099357,769326433356217692002411848924582027516632878675238046,769326433356217692002411848924582027516694469581118623,769326433356217692002411848924582027516698867627629728,769326433356217692002411848924582322880807615419817121,769326433356217692002411848924582027516632878675106978,769326433356217692002411848924582027516681275441585315,769326433356217692002411848924582027516632881092271268,6302322142054492210144472280828197917788010171299811204262,6302382011007831442193995944051383736224899165853660388519,6302322142054135332883757866390175969416815138003992714408,6302364052075711920058937057172159318539153620560432766121,6302376024697124934815642981758308930329650650755917847722,769326433356217692002411848924582027516632883776625835,6302322142054135332883757866390175969416959253192068832428,30255578934535570726061,34682797512225863113902,93910044702912564515125380154966617099073521884337,93910044702912564515125380154818808959303222205620,32470161148247404027062,37339633152164432026808,2505892906980683546669371759801,2505892906980683557664488037562,2416677798529620899475105160380,897986070980790432665326748704344868022670013302512872,28383391822673313808690925664309028184851166324412991010958759714719440110,6302196418201679695936775079807567713141995955327493119218,1904777181687088712534137759958572954497253979526066067979082120443721246265744628,1901695948751124676768366894326,3464771155109312343789985072657672014818521468253106723576695525645563,170825595388028443832807280296320998656,305893801810869576514280705,2228556856904981247975163075846,149555919016413627872089975658121403659,3733767407458171298334319975702,3723878398533530386369204690200,26861197825993812516122,28337477852030614412573,35569448322215824235807,3723878398533530320397163863332,232516966667288711634101359152782433287719756681223944310606457087570310765863,6302256283135844829285088825444599791141718364138902035753,1047163324440119483613221790676223761162345447661891247469924716040578856883280777472028089653,2268124992487119618989626268991,388084079742198385351597463,30587141450182345155275974572285336,302264220284781501363101093,422945496777891268364572770241883123068899222264509230455069253035,2476152119350389026202514464172,295005647150023189973278126,30506962616218127946426125511302576,2476148492572930182314990345649,3819512132756708787,422944492147350503885988809802253164523092415295245997956060847544,3733781919733761615448401386937,1047162826570418516849350686401271384754307330123538613110127122866519227332473194411036417482,2476144861072528324441068772812,162184964378319168934655794120283397584,232515751838592170437984454298672772319347682898359437497525114880113792949721,21238985370219787020409701890144351305506007923938925902016392224086645783983672084565223732246252820722540213385255021321727]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 35681511092489951893237291184786318674575802186830549300077550495834169014775948630608314286322840391794106901958874383362575023065239030771229768248066961484679708278920877647808221552404177486313917227051369856501904293073791844551358392910561988490132685556622284128390708175714045087014219084632475213409065471654721204076494238674597618202223566941573580082788918644971090090588891608495629939758294740776595714309115932599296863409247495495485048004417176193757191836588395151094080934190590977508319532042894204188595785233579293082336389829855493951638965228521050429399906137022791339383905271433347254935947443668245058414704761383957093126035532794015515451387228277088084086929057096012405677519048818589242322271646551846676909872318104414245220943947227085581840857588093399001420477819993665347239766426483190271684636104696538026632428403975544350446394946965616053285851690574052748845964987425574971553720935509995974946467810605187650559886391004938999270744065457926715144086458146969902398124938500924340937918154795365950603766370422010501967245369405790911974799031026177805165280956471754291341936902778568840835275889110704812054490602339908818786705181748512660203564692970248035454215987337175103829810691265097657031194534471438220957089539065627568591469796014861831512988978128477048281106726021492889926564337048393641213815190135614798474919277807705064560339552186072718051473026820772925133963680961944690135151633364874843590895355307019196877659715278052445019187537364129844996657088428577060285820937603628185252145530436717625807715859411238708291797461571559475327583729363760293739598116401060952570324708552159970336466273131490102253246464348178353826271537521927302996333080910228718292530839891349883017009957143275852383231763442997856506865880434057729461266074438770839591523619642641467308027756398864122108524853503025500477310262688778675936747513266034265263491307247810389381033253908276123319057574275030115240203895590650747877101067101170942186676608075871497961588515225443119023610868918048207124825627769690630278150691748314614524845900777472496709118818096901748356872367871225421868589489103369921431410354697654950742311583247441305779596577862384356419469049237935414848055590502646641109540576969615442575312343878193677026274788698951969280651411495270926304693385077962186798635272630150249669801555772491377114809775634234165050118952770815067216892243215271559025420485314619504327415135284182614062478173853828910243214093807131867322317816461074597575457167044214404805742538159872289912959113255891119345326862689844884763125112130026280323084109566071713502092433470673242216320049175790746361003720690157007302120776426280750987776895721011884179972989176907295080616664258605582291571036093267897904495704338780913788360586105387522428290077680570962277901542370019140244500034948710169242913834775075767980672437508396554258122793744054410947936573614173533111705573260735526595957143182426185685702519839795277723449256785665599678861038848339422359907213059402316220747042309644766813962208045713802869505535346599971059497046936154144121222467791082068908298012047438411489652453122087304096375930962788250933118897723738341197303656888620042964665342868343354178715939176557015487324855680162036996601368781722584274821663501284006208438569591158530995419870012482889690252380)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37488252071820866035239,769326432731731488905629933204205332432003992462466600,26043881732822558899625518589288005,34240327906621554663030,220051213280179667255107230,1742414542274605278140960888175974121742201,388083340809480362934345595,70273941125636870630131464696450166479702181608279963106047190945999990136639550817779022767473467300,85080734133505068915752721102109679531,1047160837459664790735080467288023816109699906057036932821253797327817710111773149860394868685,6302343101084856064850496741798490724040906485896284905423,249913038346299138246847887147439759315,422944894127087807089392375818792345370283358344811928796377030616,1263263743250454872051976515639651456425946,18778452621245858176344090690109383340055076829,8578357880238829443893370304304970147825935623048790231665860400547888672895427289839115659812863]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3970783493108878612215512533230449151902559768351688880124628590869707873500420393868560947088669715497552169731989416743248569978028274043091171241463367126461609807263778543990906787449075281240589196375527769386390689341383059281206168208905957340167442162259874407511785276836815833984608091289059582229321148657145842239997183698819724666345642754956857268575378569302721154634022732026675961650815019912906103563750652475846440452736330782789652665202374114071907218634425512252016944749454457080627509456165662691210623596564125013638049266755074219397342308322941400462631050998583182997787120287507301627378271676043852324560821795286951959839085981693188065472515504943827367186944414862513108445879149642061954180067213548514666579860095729207055640558447896801658761097028663530808331566954013596266542160509854004495803278158592722065109217839536019589353788345698615156131511108016474310274768893380579572558336142482928327861314838728427173042575036826075649105990546674635166242836483980543997630667108198514613472208297240748662402732952437883908647675331179614915524246341120010476157417239320630420609757156473459383976576463145148300532857896888448886759110731091793777024481787834661294294337034598347177016332907492555222479287396814844205177908685464567425358354782479076191748995560466781014191883248653873435082772714018537086363579854172278463148095098862477651592823303677273976750352330200207112074613220857127584746344681006405671853486446516562754334991446962635176630712528983807514689161370572161151030660989167492749367947161265814100223809106182900016780840918188624590252609724862888728132441008697014818807673102876763680765669527551607408293468404843979242203763148157270962610586360585853765195566942835651624432822189873314784907051546883858989570278361290706322600966947921926248356012372727739501904753717829240916736224751266136506956147502680690601717909988553776702549089701180657741561950191038281498370568805727518127038412530805099612495294863294558077235288871572040277981980262158383988125852039607071150158310688727676607738029152313763153854183484072830652996171900913973068640872533150006105733370841028093631591549515897820376627411477836308322325049076651112091228796922382800563290785581537058173406645291698455694743911850917761665844308150818788507372453115885299270013887616416980791727208249261575937116594496258272224020340408001509972303013975569006453081120298858067153413455184550247497662657951477926874951185166672676143443662694847032497762287859853148233475750885180421594215380167600874431755292254929318308355855978233642242322904415011825732163574536039315230804440609381984192850336238575045561086924871187954057920106269611721535999899855815948947918758027041409037271975809878681430215643475721874422297444727145411644325027694017009994658518218345788418503744937887611759420468912006711638271710039733753022497330655160297745172725203939099232)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [295011698492852656843923509,34683139858365310705722,302267467019820483630145596,2416739461273719753907621896268,27156778182317086842958,30507259808878185001849201125793873,2476164203885642158507327037528,2179039251643550627919248629857,162184639830051325739460439622682812514,422941679171984727846792626355343017577115043529383711292849037411,2129510768264001333967905726564,2476109802223759500195002425453,18256337770557713761610021663285363,32764300128355721912437,3723878398533314149815147077750,264782796933714012697239695,308303831273901288814616723,34978161647371867463828,2238410805652363463629657448651,2456291877425353621063954342155,2179001772729533281170834891047,411048357058066173695500598,28337333651061303845175,28383337892912577353945211136144545368596412370021981094620935469252649275,769327895348406079735079293965824700253237867141570880,696981374102783355927101626065837685743937,166172485670591416561234960056685764932,16950613574683404086865992612748328347095572805,3367337156862788462685952024904,3842681951956134581177951199561,2971262829455368706821523382604,305890702469599640033042766,4040787420632753455921579237712,3733781917667456045622029197651,696981374021624002115848816784934402695509,769326068471479198823063357271313790381377198480597335,295011108088942715088806233,85080896432399607344587011642351165787,275661947511497510402859356,37045314008291889783134,295010370201160965587345760,422938465295896209866241542429828539299136161580666027869547700598,6302196418201679695933451441880925961598317084459710980473,769320586725182165293957118472129793321221400057782652,696982703574217583366856150860193460920705,2357267556533577324573147832706,2179001774795568621825156587907,25151356650877569018342764038398340,3783299521305176813237878628741,28042438110221288939911,27156489905753658499466,227305653569578170133062027,25680714168521618858382,168822178809387606603971444087015481744,25962752079892577412441265270202770,1862070986719092325309359890836,31879811277092125319574,3733781917667420008022474760600,295009779833293012843766169,67797605706495997293460516603259199899,33101942368427631102561061720891804,2357323175976059072650696008096,276876482852898333780484513,461828554846816746537984419,29856974740725743986936139279147428,34481304692310739782954165007098279,307098446706524521676906921,307090477604956506113712555,6302382007354300448890149670920194033558500176031043199404,25962752021863400093087530717979053,305895130084535885419651504,10304702164990592849198520632844726,102820192695,461828407020607583086944696,273244834714925284021346745,301057360770741099560051130,168167626213903181131345639724951937469,2080011867345974132072969990744461946954175,696981372966780223431342817348940668379587,37634727000958949564869,257529537037775644066324935,555407955725550533873889756378362844357065,3070244848864273304883368337866,10323273131373531958878941419881065943535282471914682130897,6302310171990930002831293844862154743555064434185966363090,93912096600147226530161046626687495403729168277971,769333011585434864168564892847686656785037397276926421,27599482034482358165974,162184639830051325739316309040638861783,374785156793719442013102553,257528946742000473762341339,274454203490631046900326877,3763492480676610709049088319966,93912676283409441557987341170012705224439648133600,51627887312019975606151814995195381299140243379566172920259041,51627593060903142344054022263487423068737579529486341496021474,1383073708244919693518825412260563230990821,218839483177187659347861991,3723877189608053051911195861481,10142413177601617588666006243123693,30506011840789780536712614946054638,25962752096817538851015077942567408,3466348180898894686956422930930,270826097397773511752163828,19797493857452180447155474391048696,1222349413294162073545626098050894122821298744963394791440243718627840635756397198880843670015]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3475121947052365853750785786680321387572454244462372937104267612588186333251626135969105756925963102861887105809817832939866183511099844711543159154083733016998165464633798017040745847572115200003854103752208490545178577606097765210912892381177095865337527213974741350490145097318378310722638176361378271733210183523086784760724828701216344566496333532311623155773434349903533583281628262371483001155135370032976686439312405239294780411998284387880388535404783648297034307546847252390971650117196290358264769518752408906341040000877214457847842783781995005105138390992041216702520229260996754661051598758022885887526947265290642832038579440655281623943273511827297628233776377002356652120357236455833262144725046516039798722982140256057667982084487455203288554141837417018376495599750907462863518438287653809303647423633633767959048837569482190611874665937325572762257569342705446242462665715419226658638130344858235615029392478561497048017380849295962834105016741744979690462509755137391175842901474120383012938741781957853967116043560057883581577310788540108443512512565133343618165022310060865549609106309139148273977364052896693267536480029508745651778902111869120567000952810094358835442166436073558148329956422761466575355859709159953935082917330558081943712641659857860708858679799559860410687698070560291797973253667524359496905933738886494168793195248456023108672376484679992448478627213738123217412655723690497294972769445485629183720567938998912854880889308213968121796415161275778783036149032539122826971173266403016717537708836416516961519492432409480072274663649713163817821337320727365724652754215495006600655257349351110016965868330586989136557339916593854783891068365875063965524744895599562202263582012392278817834786209853351763287922181600772938744702212422911505509772028553697159096309065937314823337970373122402053740717310337876359593460326119443473715546607107331095009995269800243565518465831146520222325301690617399358365673572822906665963206901203828860085749931341073922727831495878000287589029455924876921924301863533792723748144782928698430620790066873470564217060684086244444901948981429713089325960499877108577214290061264597827499850122657251144396914288503897253938877014198546658004233528205388352626159277251726456586984964610107282971656629240168688474470393846798350811545568674047344310416411504642601868889154951253886980989074229757004467364016232292020042408627833768168999572681352619342045651219985043034679117767483433814832842962461815528084613095140502327881170310063828000785143017746033624269215742836880320566379198458165128151291932322246616345058402632696067742157865603605611887625650831402050776125881708461394547675962244333010735823463063940457389533942490733718586618398448040341004656475803876842520926902960460721928323460193443530004101609240506975680036619223814303768033604104563444964545074613180494906474822750077742478496241829555974892443099794158230447088564619265466659102833796753329456666366901138211161151928110815081217327730135020511725181882348016989619835473252765314176056129597997006324367741362583160097659099554752204092566990528322133906366618763727541899076264809076740994208337517056733834039431932945632942067400496081649678338308755739562550724323578489760471196249992366238490827951785327305719014336582350517926215736232735276853752851727560)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3763491271455481086042254516813,218841549482766276981727905,3179172683282165060019736486617,2505892906980809517703680074531,28558900518836120726619945607930660,1241471045228968924927656273771607362642798,305894981537693609132598127,305895129976429699126928275,769311086206259728507663725313033486118887927598818209,6302196418201679695933451441861116501789946197495887864739,305885979526585640750293924,222468326869545973668160421,2476167837747515529981718930342,411063852395152285389956007,479958309151519384916861864,28558890586300848794977315641631657,302264220284781517201023914,2228552017806835285576793924524,51629113491053050134229451630318102330744369873298269993870254,25962742176372263129407868882035632,272040631477986096472171444,769331914656434484022981157142930401694642714258613174,84415795567531677508404396564602954680,305893063778893483495564218,4413800345921790911,16950254236503935526301952709224730419492758464,213351479155266679680882796648219747270,3070166259093691409269766529992,30830500685096632955841576960926665,295005647204103770776642506,51628230591020763966833850059356767918715912781962862199743436,36749301299813494137806,284125314881608709078590415,422938465295896210231839964667034112023885522914464039730159199184,257528356446190115056559057,227304768017763045267350482,227304768017763046341256147,3723878398533872664338930377685,67797524626382444011397843746247812055,6302196418201679695939433860396933875152689776146234385369,264782501767774641478083547,6302379020410953558374693923730888963621042943534489314269,310731423983107889223967710,3070196483124643542324197762016,760331620324931847815167482359326480109283976615994367]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1722921936768687913704801140025336597636320168939475068083132783364239254779372731998702559311695504844118777060329850209865862791366449797104812554957737582504940089733649964105365039174013124375591113110332644751574862030765755009652379419435720537029274421779265919302968018641798876469559256118010800792379458053910935010277220304544606291810712341009319780053870589131966012801435068853313791296630661158165623442017513731976959524865763903214894802965589383213588454025976553360345047203425307249404051839791302074808911010592155731956503502241965828276488765498488849167723383792962014520605757769489117899738231484850307165660852773013249155195604734054560095915575594162335403544415047879460190649737850357071360597674833689303439394155443405575633238491086286368296123587561069758257220573048166755058692647058101868265034359758170730719175303327395703878020658350692259581034104251732428522313049975094163784764244260870934493370270576016094409738517297404043886360336970110533468955157318541568556365642791258479992922351235254444521109861644788591173822988053995175681912747732366957960176183961359544055048778930385788580183050152139578898199165408053907703120138777603123211641644996331637369413216683946217920826113567480962952338420699196719866897956166286792874251889620192909322337868430743470644803591912820109028309197981416349565349704812905635835082402289314868730134002788181106141200123891740527851330872678167079156017357504825903769936311097841796329122500692541968357892430270730370013350018523517858080453622244240543356151873485447923254643596442971032168616365783567160028492011641329100328980447781302565256591930760479317452675418779493108846511808243744994993017166502310590274078975212208672648949114650988406889685558756750544153093129998294720266576183720832575665110754468719488360186624520379987420178209989345573749403192212285138043593453397560148372319897285459371765775229232528050227928741531203638095123884267508434083924349274772195201689043429247321880445542796118575678958695602898790300236298458172151862696730357761932555361219909178118646776976134098421501016511858850527358605612693153237239918888540783881807769048859450127165361066441055287515892724956643627230371106874820976849572895438127010071972602937134887719289126524106438923678814485363595154635209929596863589591655599590878664426427933434283761300136962766888727104285315808795515416980273482716805437303906160306324441194579135034018367850909747398858796605022965936602568308877367300927081391280065333093643532483865347774129145829797084276087006987279131949207570965722560511608110458525829568836213897343803718112312537180178449184697891004719540872114261515979739125730497599202525182663296329536451426316789834229768937778511270356587038182568575754161073546139185527641094661809508182904055712851808148041260748224007672793495689944864769860163938703531067673317312805048324124572982552302932591315368490816299441540571056)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2971342630513169611492443694154,2991069870379082700797845644372,422943688457640045078763755332782626120528873058372876595096888409,33507511276721658901699567054595163,769333740552128576199649675609868674336066397086852188,1260165177169609706096111527340017896493736958324057183,3644650234838800546445638771809,30505982130228099259251362005558370,769326433668520681585643068168144416591106117457060964,34481304688683962324103680413312102,3723878398533818590357076354159,33797822254624552363123,276871759909884328860099700,295005647150023189973279868,273244834714931881091114109,625363248862177752031207093051114491096197287082891502167722697865,37634727000954654073998,422945295861461171344498352052996890378955518918554992201184355548,213351479155282402505389974711704528097,25962752021863400093087526690989282,25962752021863400093087526422357219,3138925056327962053575500229725352703360107292827834459390,1852178349983812710147732481280,362693684952237913229600002,444903593119979562163774724,30506001937269170547213320898520325,299840317068524611945899270,304676020346983128644855048,307093871986212386994332938,227305210955804592599901452,247857539806734889492555022,37487243005998113793296,276871759855814746395256081,35422018535405181609237,37488324131611509564701,232137076789023220387849504,26861720371111921394978,93912676283409441557987341170012705187056252790051,769326068516097022773736808600631468907868029762053413,37340443892473248228646,31436639006588096062761,37340461887071689811242,36750039923142027224366,6302196418201679695933451441861105620719699902884933444911,27156868263103848162608,305895129976440694243206449,454574999820961199659197746,302264220284781502705280307,295004614078322860752020788,264782501767774642820326709,272040041236183747312166198,513811036672437910421022007,302264662988605082016064824,454574999820965605759788345,4209143639198070324804252411194,3783298311641415384663353435452,422944692965566191376033021082610506871752070850079938556739364157,3723878398533908750318340187454,3763488853161210071018967541055,9817805478959668766838805465539904,10304553583165017636569135665096001,10142403270453049909069244167628099,10304702164991478743359784409113924,20608176124192823071773857920722245,84415876746671973370733302711711671622,84416120135610193864954839932163859783,253907698650631607918955630976775791944,151546758450793407056514420380967904585,85080733846238899944036504130804294994,225987908146235002309253588375153845587,15612209523925131172426983630989572082039039316,9244375313765968602896380110397918853172734368122965009749,3179183572322485750752964519254,691534197289090749127813928426111381808472,37045548195469024044378,37339633152170874709341,15173045043069165167555012233733475,276871612173775768615232869,305886274782583806887896479,6302379018949095109120614515556939559412397567686647129505,769333374329280036894177244474330781466591712249128354,2228535090779325331316591240612,3783299521305122785448399152558,51628990819565281724784325917613496964165544266157516385592754,769311086206259728508231632781931600423663624202397122,93910044702912564515075848041709781177175838729667,51627593057908160069119507301450252795634971660615103284520389,691534862065506381993547226121776928302556,422939871072439806325775473467491998225112308589569603136910009831,279289906552890390252824044,3464723423825426893420752678645695779499432014114132742051070246921726,307103759981406268281628159]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 431829301665511769678450554700259511933076522591162802081313095140089775592079951814391293405390504776886342930951300410759971766952632288718126302451225073332916662153175821053577565353212038536515874000247911912114370600205116927436590758617600612326502638087179893207527853172257483340150248277531174829079513310727915092237972375984945312454756289760625396978937644957219794394730345852426258157674376127485637026635638788515008337984166949895099665985360672129997048004853246195329995921516941721864647718714681150403824605304099471849897707775066074445854975162856120266007246266048439651580336023513522489483470776960818031143951036297878003901444561224599111389419290566398054813107553510258257901436935364183057224177435438177794657506170123897227576916277334609121021867135338719445172031812018664351890362847198706012750740281233978587978123562073006176025709636116746579530912645238712769618634977498079037011298096275178997661196574795775258879217857510991174297859017775852027927727055598649648632026698026295743396414488836748229950120869995238909513096994281613252342950309972716174262676601503542423691148040973392673737462735076243151965748867808204600653120801666081180838112825368447990322969793275260562153934259604359772302308455000391858583923893719100215544029796007419803904088455832397469500919611421747851549011589099943824148297336747150323759412234100252759436869841229732084809775022907044521442933850577713320886634750060517026116872907506573582068894529446966515080140320736976577553740290501352230141658991482676899841634290195974543068630945610789584939003261360025792051717370146778748219417976415634315410899472362282596915654463663194218308665347967375714893966839845762699017766757717968945169627263907826893133187256448941830077629787864712289524730844575143773076364126863868045051382622899948204782397587249845388287365019601604957143824316051359624057210542400182565340301273370204031661418684141229828165317305586198154785056283089886120724432310368120829004340336996808369045721468954531331645341652600904264882054471621787638776103520392759018362186558884764546972513642232005451260878073433967019600445736310534432303474985096948848485546150429194206960967872319505230453081082242341597394474246316221347369523129541522886063724401175666774313625460011293419687000301897537593942910032605341967142774050907710660696242643754138637315228172727105786041322071954572670163188751530839763020964606901216910410078439227896160361849660047234521026863190597023686666448419168358936216957099882054111497217790192697864635054997599159701076242594304497099531033939473996635842572002721283294475211170274175038032386762334361488183108252170437567315438792661596307184802573371078806221926956818705375968334087449392360757705108875002988043833917604681456950785305247679424010072521435028660258589455921832740934198201787319679562057057678052991452617781720659760337331952737648485797583807699773373570022994602280519760382933002781699285381195406185041614143624354654871884459206227495283148661696456537863424289034210344983072624280832235161181474593217373734337991027111856465984272279153145490014124858532628100053773001872833808555964739290460757073671725356552554826)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [461847149182795861154801153,51627887312019610007729579119418639034177395160811941658011148,696982698705854903083654755735878830335501,272040926085408733606454798,10304702164991035156725125017773583,11330150744196831950314472533003018277996996115,6302382013201020709183034079401988481015486961237869635092,51628402230521340946385990182475723397333746063198225334806037,374784418923954293264590359,430393531643407235837732377,19797890041790804217986280237180444,3723878399419406473867554465314,51628622987703091963665790144468725358307351239327266052154918,6302379016025690421045235371371456307139307379116106753576,51628206071092110201820549614301469606633790572097390368957995,3783299521305050719057461847597,37340209683300512245295,769333376202711416948055752218742747843119990244288055,3644784439772309608445980976696,3763492480381246611295070234169,3763488851832612105955277448762,769311086206259728507907114228273173696876067987826236,227304768017760847318001213,276871169560024181851694654,2505885649293406934004113483327,18199259295180862886298241711057086235334223426,422944692965572178782865756459140657817590501282540713998384801347,295005647258153567937766980,302259054493771569484637765,25962752096817538851017276697388614,22433835080338885355171,249913038346299138246847882733287089832,81853548034146537164906132677528591316206136338091,20528135976995314944658188500903599,299841940742280050640725684,6302196418201679695934781237813890340660805818043891722000,2047303560868891409645643513775436011087635,3179184780067605682460779095833,769333739704673032742981083198188065040729664296232819,23319422911065019688824,275666374730075200696231801,24502408684908899884795727566808954,307094019776269566512965500,93912765421052697756012154773481363173566953301894,2416686261453242200228716783495,2832519253416520878227651766153,85080734143406172115689785660422924172,227305653569578170133161869,473913974660849086315440014,1822452069906255648387078727570,25962752060549764262578407898851219,3793203037191682791815397779348,2466252220942939755127671760795,6302196418201679695933451441861105619686646164160483010462,562779347300790093136547526677391246241353736655316908,769334105080082365468710673746775685259370309332871099,1852167466109120750239638464463,15254164774335940580136341081532371,422933242330383647286137789936339690267311317628100344124960778196,51627593057908160069119508630678298098146216306211188728244186,422943688580137911565862128055840793794872003062882101871222564830,30587141411496276097635085271476193,1862080659601514875592867424227,15603942030599425242937995939748838244636654950960918625095366058815403625370020587503,1047162826752439942308208582297803804383485148122276595598721306938826833557005577096282875899,28383405302651066463626548910367804712067803674574223651928639553276389375]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 189854262597465010074818157305962490736045821443237655425520671804899516306566660042710801816179291688270508833547125455307122316753987819644003156535537686666065761067428987084547361611242454588609872339218068102938159041933699928042307610295161351107453054664052988102356397494822780403219142022721249323675294218789367180624729853136537929501695994951076280221963100121189391291831953643445393825298768717813756140200808231466666113057125409399431861763658480329693059695255241755696228496494400623178203824263036433806934385809564437330596656918125865180226572999275164713677498580045428603226124415036948086859060148833114552588601778109532362148584267294696942550557665515233997454225893894478625769634621032921863714235573630567337462165643060579652778250057663312420523632916232240393243023882047270788800810957692755175002665657126786580373625960375688686069269743521760964927526005136025149692194895822760706534320606133741585719808307360560080819854577099682255134280372898096358203986914915995936028010767430563279998182368958839222464662818266959779807156817352556264700266597574610535338815287911068732115283532026361245162627833530717236801763604279541497889080429248623797755988214292180413876051005878261786733165782377300911227187357154824778643731226763687941365197309379612895574110258265361914251685645386394310468186511558777051040130479468754483533415195187453100973224929933894835261604006894241283616562638543014992752298976683451213082121560482980790556499136301130665321835782565103472707726356237047074636966708803880530405038254767311599715094549182024330867703982572088546828225581002601506554190721210005821677542141723071448541824400274602946332266863390970882688098720074321963151021837787392478945693048916004270616268757345318909850565442429826445320168186940708044623598697818959233116772367677183989704360791323078499077614314652197746525349425739219002587507511606314257504215344853954982156176287275645373540275649153273642420929104266739424545850914359444056154849785580846009790064156582324969786859599336997349023840860528325911552437959563356859336555573745392290064201062939526905811750673311776954310292824963228553572798311043772350552378981104601244955156860542345150012232765146137774849390829467403865157726078104272220235994624107839244986772587408006523305083273403833776675923555677739885323109780031841537641030476582480219338198817874662929913422162682398965741870485151550957555519625237687299732172024366084508587610711507763770548060837573132452542840037067147387589338149604885480441804693292152294020001025652589262453908821080099080171435284958529536797482121765660079665022550136483191077468755329258312909491613383810605327155286337245132706382130085177046644381131262908747732652796264574470204999172526440781197622078282477819279792755716618920645385999138737198807288240829903612534100876242543128929143862310928874755544112188285646803476422159572410610215759616980442800274690166593261748636741366932084192500206958765165195314186136026913357577187355042884252724279374626742800526262309903459580662074495120650804009625591273883902)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [305895130102515090966095959,305885831952626452662233336,51629015291595776954153512634046408696712402631758592873867519,1257898213499792219662293149961,276871169560024183193872650,295005499630151179220691211,85075865770817532749033080858889464121,696978714186270099941170210876477594904894,23285474029140240649479316111665474,4090275999424091667344141691204,253902021709162212166838597,30587141411496276097637285905606982,3723878398533872686337485449544,37931064005960353720649,45749042318667342391627,3525789855851890215112350804302,28382839048323957907374902676581728958003676443148398704812561079472367953,51629113491051953651162307687285804225471270330065202491861331,284124281611710407660218709,28382569440628759253537413022173095648240647472369395030696814857112660310,1536052949885359141953675228145178342934302416872021890720242464571364303830741902705016645975,78947133620641098965694821237295389885440665355167201163880792,78143664598511603827923840191124808584179563858275804746230105,81960142453626705732336000160435069838921650455392889443985754,79549735387238220319023057021923325935138345964718700191033691,80554071664900089241236783329636552561714722835832945713097052,78947133620641098965694821237295389959192519842050152877795677,82161009709159079516778745421977715090485071342732786834483550,79750602642770594103465802283465971186701766852058597581531487,81960142453626705732336000160435188689630706710478067994995040,25560142335337309800763405095416382363048117735987170803961725197628726506498071669090,232510008857630795804978487477641999632059804939676095638927263681588010658147,28382569440628759253537413022173117428970586443614969689611473407610857828,28382569440628759253537413022173117436946928073060543215439269746515847525,28382569440628759253537413022173095647576439182122773748459122978684283238,28382569440628759253537413022708373437990029754097242146119527969264445799,187506463609052629633016995623190887371631965203949627256548381110228914803287227378116991,1548324409729133011499559129269984814387532892719261031715534116862674662504359874249133009281,3023870635284406556673138674513200999426781110408529949989816557327667918667393410,168165922006167152836468879915262617987,37340209683285479631238,232510008857630795804978487482757746033560835253563987174167284919290468444552,56377825827973983316361,249913038346299138246847887142071052682,302259202175828145889716625,16771401880280056711993828940915457545364842902,253898125888145605391393394132514777496,1257883702847407272653900196249,85080896283817785163665322033730824602,232510008857630795804978487482758192059361817300069342453981524687028209527195,2466271563903627561578576095644,31732093114755835898269,411052931922660649335400862,422939871072430825032794031574841126070966510230457164346874669474,232137519637010374876735907,422933242330389633962576556689531289576518262534899109862623848873,162180582872703585534407842293876468138,696981374102753636903678039636835883821485,37193103907133142903215,33059303885337755953586,1792733046039857280826529819059,301050276356226713811823028,307103759801255673231878585,307103759260823717947419067,304685908162022016835955133,299840464462251830116395455,10304672454430092307594128318245312,3464771154908224396927472212896269774879956775770795368744056828373441,299844891680750355571583427,259945322245334287285594564,6302196418201679695933451685299551765033171830304830564805,257527470606111626542819782,22716853391916786698027702912461265,13871760494860150426920839419245234446411770347,17282514685516333725197937416350188,232510008857630795804978487483123745940002975255159225479404304024894773864942,6302381995660681484230501763884773198906275332229984332271,31436620998791220079088,27747164064665387051505,36750166096499361032690,305890112173789270858410483,769333375979546072615270209571422391030806237710395892,295004613916182279050865141,425564321925098646422989302,1257880076069948437562737535479,1257898213499882300444222695928,2505875973606628843156866247161,10304672454427731124352693495114234,10142403258357445366362873000667643,2228556856757407233812298639869,10385831768339709429784969992776190,10142413171556249846133802480871935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1337583250586209356162101103680699039080663159652096176285156661776839015111967810606002064554388823011291698139827576792326048933844996572475472433978209796910814210439473713445784256976522981181527552044412402692167375797935791247267320679603279148343664385947084501731028927870295888940573463780685626055322548343872138773371033887258303614511811020246913301055129217359209559262348183855260468944577483833904817997057438470367189624035358089736847064461385315883128161287906199367932502450188786837263932537017108523000652822404886928553748820876088086912935143563559471759943807234105204940441252343020554997784526483136708512800754452674102797263606835540778082487945588136768626722847106095954227005617826565329831068683215093525593541807131854818106517992075889407776690772612840294559724166867971369646863324598097842173316296409034279833190866502990093009758949352026364582289137927724906642917201421378049589588536881477568102340580544986788433517098886312145587450468077377760352562509279688373652246825461609020354182053770450230246921550012916747382351498847801248041899640815595011868417444983106489566732546880033913601910902343265499474262039588979359727150350109935959028638371015373671605271638244592620142322268735096203377429257645188241886826334105026136663805198865436390817474401091757789412847216469625818947908011399224273553740059569163750682025569727109542389865703218009510966882574512135341721939056515285770254283573590909094569403290098999467735800188288616524168959611562022915270075261387718960665268401842969886399616354687066771240544797280943076590109191803349854459579268777935365968942394690814934834829131198796082598501912215649418878800838213726732170647413020700418304746524817344511704400961553395556471425207236057351095428466683610379494741090876656532298991168763761587895210755887583238485054969316782048987342054335029665143520389644414690165269230895998640881022736261984458546299048597443044309080925384463670267764141569076765384820358031897995015977524121576302381108233862562859139923029974955105812796244563028797752184360555621018943968189818939656496653040379244823445435078064675735825865897916469615130501773254447848713259544689925846870528243358094364141613882276902624171007414297261596890992627668184749111254400596707829266387214127915493556670522706372653100049527153274208859960078608521395443948798870740161911959713772907689696328871550738820261380986005304796586348018300748146978523797597670501837414494597028735289257556509964519492950006691414879492053662469295983676322448361922109732571265206977027883084266442687718666024546548222073459343575732719135558559547597866515878752764771347446560450421948535578245467787171852424032077098029546682228494768913309177626489243629632316708276750854837212778159889771438328455818598906084107215722993243331194395804022372890970733492585154097324261109168079417941924520701534523952361414035591758681152254749245305560372760938305324690949357850300319503709790598707589008014248787297525491430926930433113961421322838832584614637269406851497773841061197214953214181566869309087180539264886948833093628524020444454943256871807013001051997757667609184827488919925092654005312745202770139569770844650010591872)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8276074915343749669611879468182016,85080895838114635157125884663571360257,369124833408741034750138998353662231359001284700738631617061052140844565015042,83086648671663730686843616574586759683,2545476756679745222442729482760,6302376029811220934160029173687054071873172262112094628425,249913362864852796526000706704977439307,1219712913545100159365578365446357834017357,2794064039126822793975725704777104598786554575023923791849606865932118564932889167,2198807602513800352874669484624,2047287610133179675142859125240225688463953,36601619197037461154387,4468072241212074581,30507200387757775583611032619199065,2476177510334555939558418131546,28382569440628759253537413022173117436947496020153198863878075439160437340,29856974740725743986942751649835613,51628622945798917107322570308877139380934867652370737535560287,16876708002055585573992883529362018,36601799407016607525475,249914985616125770868377612486201551469,3723878398533872721526152505970,769327529482445690179600501688206860093072357369227891,307100955878227854523050613,276871759909884330202278518,6302382013201020709157778341784364194866653654394642803319,295005647204103772118821496,295005056854223827994552954,307095495659967842331961979,295005499630151179220855421,2456305178560938499173879949950,299844892401326293803313792,226095842198148417166551681,295005499630151179220658820,33797804220431612357253,15416493386689754300513593473182344,273244834823031467629718153,299847253404458930050738840,2139382855178826843498389613214,51629113479080063345663801410549207292778125816586108640078505,257528946796050267701947052,307103759981456849305905837,30507259837898603319098197885758126,198285677884097350955346617,307103759801312864211086012,11463628503773506410531720027342363155093695166,305885389230755488955804354,162181069680249471591476993420529707716,305894243776030252389771974,6302379002505328241431025881604977849153359192055121980103,29856974723800339592255804840258258,127823729156632907267179084508615915577940498817757595544993373794130321933048781784427233,3783299521305122776650426034915,307103759981522820003572452,1306838495002627783661404677102453683694311,33060024428307821406953,2367221851732320216593109101291,85080409535713575534448358878604602093,6302381995660681484230501033569460155032375874935403752174,307093872112330767941446384,11463628503773506410531720027342451131056302833,252573441607618231214372233678394141426,290177175950145429935926003,93912765421052697756012149936302345277132674345717,85080409535702692103018822832827575032,37339579102378276301562,308313423580819617781558011,3723877189607710771740029987580,302259497341767516307958525,84416119897888222538150001747999337216,20528274684314352480884928457845506,245252951014500257569193465950643170055,276877220794718876200479496,425574947808184233476795145,2476164204180808097878546819856,3723878398533656460770491018001,425574948528828354851744530,256320610803686895212604180,299844891680778949317241621,2476177509301538271429878000407,3179143669062061910571241384729,14686138447473002321983193708702491,305885831952613257985698588,18256278320419099347183525222591262,15416493386690197022371360354741028,3723878399419406447471489755941,36749283285416058596135,2505885652245102110209297263400,2228539928253491229706305448746,37634745028551598254892,301050276248127125394172717,227305653569562776970373934,162183666115914681584691928581572012847,308303831273901293109586737,30830530399284500837738257286867763,2638439471191869827326446300925427319880941050182249489482679746886898331253156673,23204007592447390921342438517287747,10304662507381364878620179015969606,84415795567535306352132763886609214280,84415795537810231953065727845861960521,7871280268180496029640906704010770290138183653419261307734,287759176754980183470484311,2545510613982238887826297334616,305890997725597805096971097,257527913670269359289576282,84415957876310391371615899266912562013,16772011610451488073078474793501454906436496223,10385792145795528748373012304931680,769327529482380352641676033933249308657147225367292770,85080409565408413800796561580231371621,422945697399947514198343119240793615329807641585817875524007406439,257528799168047884085930856,11285222542185261425393389652062990963763817338,422933242330383647285959318620596142754943965790269968644187597700,769311086206259728507501396711560744554584452620331909,26859630445771010321286,473917517336552123994418055,22718517376777347065246181375585227,25962682755250377431154673724074981,2773131982339269646157919529959,6302384988816034737919677514696146990117492494215999106038,526613085935843841649659225250570045530421171011105161327551949823]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 38323943786762122040043927646301874408222991719706582065886098479505769524762061246594517083540966311097221392706339323790690163622438527066722927444941904476786613662037643442046449532254752799740311970496118716673198086763974634450239827989036010791476489355445013506513328891656820660299587124594958112217143902325177058752172101225491143007744368646403233440718264434019278806515295653018687520203465212113792468477170841066785265371426572695800503277987698080292629532540418317934179638485566370861448346223130319722286217363928562985307632111071442664139175996788195900604054135548329443381784481110153973312183915142474113701369909337437212411103385055658616428376854675982017839472305305472878222993481577465509138817130435762736290553473520082705892555490302273758595217955736664679119901850415754791404115205535846704492290492799261414001523857823913743440126167507520169625182277544401692351162286639106590686238147921873652855952312158985394114778613153837423665888188724331541605263263388075799118702862910815530770275540634258007638058679467288282274907006745816583176763014526079709665545316251774523121383666478400795698597775726770615869965218396114170124880349258991097160909331741994884198460776930724277820108246354825484138942652943352174811674660715960194009054250729679629673229991058182202776907322610450176418883735348654831653317849179624621024151015686813050680991328360132401431554100952188164794124800515706706292186443147947995102505999787940581965810665561715299706993463119389436571309467072922483295100303480985522193797025589963863950097095709814765798608910167562821487879298309788509240095784292651785344367198113372620389363410857528205127577349470962359604122000363455731689974232676517712781080701260017769709326100048345925040656216952141291664664316318891761192209893377697829099125354309350014893281106724423487312853786312628578158411513329020454540253914083675522063928202917302064427462753660350246302455823100969775333123117339513628647081868629509237498919780636715294151116076606874182960259786302612475123996440996313324151627798979464298187284560085489318899564777228730944248294005766050927786726593041906341531740381604780231761655413452577473087052823667499644463922839220072127574963983919052638809978899470633924906461510273074022950500603380942074445789391171648167190131292701096720151473762679177271961762801351643481133913816908201476272405065377175397006161678369761839762497138413576515814406801418134407917344783163196224169917631057520459236856854888241959318320453366258513070497382380587556637190313485273526913084571368866588673619503534276863730719246032928534003222075388776305330090774822994610535082926873210682457565080890374440755388052175766998570348752815445703925803489334844994105903942404498325134026737951055959130835254859273828831523721312493550290275360846065511442108021530490905281633417068541241887764453243278712196534969973122732145984578009376035923139366971153226439819008168113835321020627529283590068310280455490449073821206825154820759605885848549244188334960428077022762362811658517307961467700849511264659310067115014668787488688168814285241444489195501293117274608908619594376460457431196751943054997144630727733230314230372965726583369995141223091859231112656305774672068231810004993286000874890257943469520269103039089247854)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [422944893857308715270862311691753407381001621866073166129873202261,25962722369331634563323470496050479,11463628503773506410531719731401674903177637189,257528799168028090997452102,1862087914927247936883016478024,276871759855834541899689311,305894244748919932557602149,47375814720003722128799,3654553757219497260254886768040,290177175950145438522715561,34535439787401395219882,290170534095339424681733547,30107680711777067642284,3464669121170502838566578738058239214873125912154467166833107282308525,187506463609052629633016995623190715690222462997072984707060847725996619119963611170057646,81960142453626705732336000160435069834085356881115217946488239,78143664598511603827923840191124808653095124770881084962647472,9637101272050915401085793608068284898125081220113183681969,9539021557435498514150859398330665110373481916293433142706,10029420130512582948825530447018764049131478435392185839027,9735180986666332288020727817805904685876680523932934221236,166172485670591416561054809473175432629,3120134562419105200288501598561570112676772184568746436030484032913662903625264566,3464669121170502838566578738058241873653636040480342979688900562398647,3464669121170502838566578738058241874627310555793523341728426482740664,3464669121170502838566578738123580741942142303966948504164981441572281,34978161645170424458682,1306838495002627783660961901197088123170235,3464669121170502838566578738058241874627379885272607283188241630768572,15416493386689754300491601089572285,15416493386690197022331776322153918,322075130760726297281060339468435952133903936789825377134116180039904581463487,159656362370104577672315589726968920326006420759309044115623927857374803103551512837402048,2545510613982238887826293173697,11463933400097743218967374826516562267096919490,478747907268022917510278601,93910044702912564515075848041414633302777979186642,51629113308452302718816264466838461159219512400457151353433599]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 17383837217409563751108685839850440083507591885746892684804790306050234259874204664999517493018632400791796860242426352907927251581523271439124411348613243933086326906880290356351684691632569078204666576578173456955843765226573445752128926390508299964497366633704429466043901630743134171218617106297335432889634212807415185375573753176273825866149391154666932057029628236473727123603473035799124861258956997978565005880091400760079750174700061975243684594735250974986137671744583000937857779313971045835751122719039460698079091162948823295131577196749028445198947314787340620544418999409476256875387552787335553846625571413934550051062250377678240939707221291225920277612709311906515936830892810735850456190680653341983325038429344869033005574379031900075708027221069609776443710902738534583245811226955427950674144539426428125728804715425230786753235745289302890745382969838851186236182510981827692553908502431580181024142359853607099715873609606702563305493120216916405066161220641966090228638599083989061250110403124589031486401171933667059019185423922815360400040525898096414231650670391495399322598227700107065603960256719660807193512541884111625453707235174118381164094071093801569969927505710099063394934905209656316481333288347830673586823100455331944649105253862685824645381378815169237487658696734349129946384087195163358146847428409918025012142860765452827536787899228203109442268414130167101506631210024756900890774373068666767645751060070815023481951689314843181064349327134255995476121395652649154283821440305586763911813701979277940501423633846886280103114194276562272868952611994020755451990827717983680520216958367261401321277808779506798291981922047341878208631797177082553524202129894764284254964008413699647102846027531814593005581849053230865096457916037164397109704730467577227832039189227841156187929590268756952157860805097522067110599055616989346163982113848953967534287520003435334153822800139764686724376890859267185396805607886361854422303777895679876768691663347492397383379683624343883313176846774245653708439311001455126142766938543933366334203471596036937174873512499408911210583079436981764733524691495240531310293381146160107161191997240057434756535074323519652930167011879301802913701024669071839359207296264617720190901765159077311203632335214039495053102010716418671358403383697381268848090179158408472369770532463474526511473360803193146634798999549621759718431865883365666270983303755769842035046561193400055130776247864580518654499579762827868062516136086404729108571328331601120731370540161125604660582150831475132120576003915855746056702563811557596916967023563740219693885931777432599725343031096475055131848496092769044996892136424470335754263876884145910276674133528722551042860324182161023954627244355673148387001222435698297974162633686747956881664711901837878955345368048190657469351126610984705169615579111392777304906626782677807342094528356878185752642273034531255604467365997766441539907203195841731693161686789722289649271641592501726671082400718)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1399368713839539356754360318774627645435478,422945697718739515426463300468095136622087127790132026408458169957,22828264260833782492585774032895457492144065730158084598364191762538258139210638077555,36602159508052907961972,2047279632250057444746616971275632081907318,2347353155739379833517402140281,2379065198036453392139629375793380945438079701152414495666802815657372853158031104,275668146175924032565718786,168162595631566193864659346058382159621,6302382017950454884910813315843139216155185243347093991216,93912810022543094817258433007443670551708667653967,20528215254728510756178784722497363,422933242330383647285959318610624904159309870409038862439013298004,22888972608526932328249144973534022911404109252572385828340175059696121199384335462229,10004900201858728727091796894584359111196490529699209162586,9710661058012478066286994265371499747941692618239957544795,9833260701281749174955662027543524482631191748014645718876,9637101272050915401085793608068284907127993140375144640349,10004900201858728727091796894584373619339685877735046262622,380875801076550927769592480293160414145113792061614555179501850937884112662367,28382569440628759253537413022173095658210425318526695377572142556941889376,422933242330383647285959318610625228717482445796176272908504674145,422933242330383647285959318610625228836341620580228042200473415522,422933242330383647285959318610624904149419652263358386272987131748,422933242330383647285959318618601164787859167964715380373439393637,23071831609742835335426913637965691304021073769319966908030717887344090115200593833833,45059183765715458343522826947468534101440586511320633742316950397301436266,422933242330383647285959318610624904159309870408858696465028558699,422933242330383647285959318610625228836350083651441318739706130284,39315811860440221836066935970268060563220695408914230606597430361773911917,19489302047131906454140086636592885781983205659095342299112035427296033209337225457518,898039056838629507665929786039606280450215577293827955,34156746505225290970786595963875188,304676167236186241732947829,252573928623278292400632431446867750776,301050276248127125393158010,301050128674154741286219644,20528284587834667214339868825661311,93912810022543094817258433007443184134343355019136,4090275999424091673941211459457,51628868169030698386360993750415434459813627832504246406131588,3464669121170502838566578738058239215684531251954708532495941748141957,6302256283135844829285088825444599791584692423487064027014,634619095309843715565849752972137214129062494639992725,310731275904670775810600854,84415795537810231953065727845861863319,6302370027423996421589585133126426238503369650100573220762,51629088887306910353247171420169008369360205743747306708283315,3464669121170502838566578738058239215684590677912592657112832957951925,305892030166734806952226742,422933242330383647285959318610624904159309870556702900221014781880,310731275904670777421213625,56520044713987521991497899448823387752010195571338482397986645781037213522494649829333088656474273938511813160959]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1987996881479205559053460350819668447253471074617605306223488380313419986622302324932383268269907369207025071851315744553094840344190054099342191521516538563868480457287885350758289926512757754393250416820035874676902560207934518454586922228505692451270827046658429678734412438866447492128911886135439694378088985593107292178877666722899376953151754743770188420559856411274543741343586513531929652132266851020391646674843204143446227566791993716858806396909080011311622474449577780418181192044744059551182631350625319404807132446449328683499783392063997019100601303815207203719904683885162714130465405675325800051254865660726394630169043974882974582915028842917720265615679588324560095850876717148837866822199574792499083846342864996221534099860799586271932726609991718712209170671043078877742960177943186941725370622279001420613885054863786144081487167664588788241137290751695416253891485970964232423129529580468767614595119501349395806741388522956826581530177701324039553016535907889197793616571851963386919975136564656264172215911705602192420701512957096094322712008603644681842839578090602171363135123609004647938665032902927334195322242666078408409983778301303314736242109422437062261256936714279214696004681471945126685246409505648322828903138953597846177768044995739273308140142851326366190382400740454129169820733027993011337818126926778590085712754369679875848869788145841594479914101120860348487421755869617313709619248176722672283440415544118020434468395039630481664347530021395754827248845049911963854664199707918548537758877759228753889413371499978531355525569642714646226810429316780720355555775075366005082454275345029089627209396803970765474179362281352511859559490345264257881638607286164290209167462142581675089869217464664076715253011157701473085254281443316802570151460887248564299346887704114614648805808442195559234241052321699580368754720643006412623504216411137621545380633306148309265410523459523516602731651558081512706184983779450934578686765631424067536691526894249499954216891234402601199003555070002662958094705773409712904702938867809492474872533686395625266709423551315962941529733842056506721842650848792664362082510962049259226071383254395345492619740754948881685484568930018970569037803210087230565247631083918838297777896067662831171904766568902922752517725658345930303431389435785127814889379689117221370730521570224432738109318711574845485926332346677045086593755558656119226823952082329848000665774882953211766555079522859435888840235021378286798476723924050695887757624797597944019711267310269524848226868326737882973228096666585333086082771835228431624739292688755531925244008991123666350051314314266644580458146307244557660750818348908733362288219539239937068560028328472020960014850000113737225741296781991575607539832747595235205919577712747090490531472937989169681984001669805243188130191912456099058430082256831292646452729580528652838374035435841208969208329505727405738517892842600704087697174938543564241589271237440455892258267429349882900347084432482280675215613)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [696970071039894946382862043457019874259023,25962752060549764190501019967271095,769318393937481058262339944506230748309014965118054620,422933242330383647285959318610624903763136416102699802136684933341,3169280048465509030704834195679,1257883702847407281449993220321,26043881735236867827136142286565604,3464669121170502838566578738058227249062429286957362757172175768269030,769318393937481058262339944507444544069065053614387440,2505885652245102108008663396681,6302382017950454770572614554760243100550084825892491899232,279812878904908067903166835543838962019,673062991537431179401451482496841442575905250933442508205371502949,8558224411281329644801517300954467241860400798357888708966,6302381995660681484230501033549615633423144565189805093224,3723878398533602470351252271465,2129510768263911259776335065450,30992789678531565426005931521192299,769324971676152621439765720045801909077625482574737772,769324971676152621439765720045801909077594696249160045,769324971676152621439765720045801909185733863864185198,37339579102378276827507,284125610047548080298373492,1257893372483076767402978750837,2505892905800091855576773013878,3763492480381408760679576809847,2228549599512852503118748758392,2505867515848834523959157993849,2109703731620454446423601918332,10385237513598046985390305850470781,10304662541237634246401288803168638,28382569440628759253537413022797641760974861219960982722556852287256342911,15173035116577784572363941567476107,290413231359897650094927648255122986167419041083545006184081269918534386626957,6302295194155437127244383080349588448936038634800075420081,28382569447211781843655751791688420946797396990768035375407292925445681663]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 150561437549557166650539569868536194382183210577561807554177624562838382380722551691361021564596719907613218216921717911863044725972145505041898695096836449117602732311414542785048556058760884706208485964459093520357237253011331374527363995242480948656521552649609264970996144664656975690953227261276693099681255471844132601801780399603479606285368018378058392751644970089120615400441367399880474776102563028958029033521161151560226983534154084228947084393077998814274373327230269480918859739475457073171094811952987889612266319594008420838599712675350068867904586012349542306980537474150479314949368637988667247722543561897010736437909233662026146526069935981167243418942643559099251201338883137058861378345061786745012148215596845423118553190057828449458321258918209985574657118887458162622445925022748339869041129456348345544849981451455007623814850486373224433632047685802765616289264838366336746445135819782898385826851629016269898611786683991460351684799440050943737709764907828608353043640430685835030705225709618568036949227633478187023002094530537338549239542954868822341174369713614637971413623542673377263374900600300717012756720783873337421411448465776418886893052649477324006423245771810022579509739556762182575315200839468688991698972882072588148293599534035007027235960362620512910525034951128578980539608627935415691005191303215051847312266582427250339343968164591043029477858817162930629227915753007165155303971503574420473130802584337743304965169732058007370410783039022377268022530959327171946975206443375222036103165959874262295132783114188586714568424188686902389373180836285907637982852383533763286465339984840507968828879087824455036383145055676365492615694354547923005522190243628609177579023414388487546126196473422843256073768818995476224269100877712300343090217681460067705686736753039307533125670257913304102255631023348718575346847665255158578856326514598326654401346141882707609613686558963879882654424640205749195642843140431249180942088941171560211657804374508671790594196872959235172889264459653995538955687294352349168332646808117182900764127930634871466896151450869440805584024555339363452195814450848256898050072301203654028843897034127429653007241961578200146764831091729784065056577569691735060815396108215130239462458166656120949648943980260636154091143707080979467991450076128117085974497770566320474823170388740067529815673400024893129759575318018858319902220203670632250492597468168036130058878112451575983434057148070396497739977155247603950366764931149842049346990883811674302793899665383123897446094419619765430051803045236404828619287744904985353224235605123340810642247673539025233520397736048944075062694508796174685635634642779676526855699638786165834080643124982496599182666679194566990989268527129367609459069796894891809847439794530950255501346349877072855030060336484950979849123787016958605483874815647256817224612688167827138187784913987416706904230969442468247180949317154566903713986723102782688960207640692125738344128)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [29856974740725743986933940524134916,2486041130340668893880459801095,2773053392567967126222205530657,30505942512520507894598563736072738,4248752881947676631532667875875,696981372966463275720961035451447728976441,51628622993693787353496570635452587589141391001955191037014604,769311086206259728507501396711560744554584452621415087,46773628239752292383868226116718351374027879920306,6302382015757979475907652339656350764037989501899279610547,2476144861367694263810945626804,212686865038479993867570992698153218741,1852162631291736444184986137271,2505894113692605609086530794168,3783299521305122719464814523067,31731660751601301828286,305895129976396709213680319,305895129976414305964143296,769318759312895838829253737595172790648957336340935365,1881896165367455693405659706054,36602375933722696135368,769311086206259728507501396711561187528643800783401673,93910044702912564515075854090766746451906630267594,422941679515263729366350152863487798155064489201423835945170645707,769324971676152621439765720045801909077550697530274510,249914985616125778837641376060657119951,249914985160515479378573167520195031767,2179000564984305291657923146463,298632719864896031839662819,170825838469883777122137732508514431716,769324605319439714599742310176446069603739918037955302,422933242330383647285959329528905203316700952248115592311743099626,769331915280779126331648314890114717416685922604561196,51629113491057069754206945857921769607187632041657507543167790,769331182076807704992183471028603542483859688991765325,422945697718739515426463295020254114698640319782342074055471313745,93910044702912564515075857717544151252598625940324,6302382017948804488202010783734734920582740411171579638629,769331182076807703662874226750939737365059890756989860,422939871072430825032793998901087599373107852406754586772917466023,6302322142054135332883757866390175969416851166801012470697,6302379020410953558374693923730888963621042868749444854700,93912810022543094817258433007443184134343355020205,3723869935314923277035865158574,305893801810869579735675823,1904778086091606415718308835919341158031533023856876104836607809902262991052878776,422944693235321325527813472408656002974436923854490710816914158529,769331182076807703662874226750939737365015908949177283,2592649582377969795278788921281066539571226906019111622088362928340718840571475896596191003865973510309134462067558626303]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1943765127842463225159576228755457042670809642175439833993106135482868824459449528193853483734892398957828588750560092546104572076752665136915133021177583742404310159384533234572459134831254100825016783113246305223292991991140257241732776726182270546175262114955377930404374533178499205355752375046602234635080286699927092290967178967690076924127774646240241595530250128714808178461048464554933837966427918317766117263216695601514953649456805914415465125398815027499861482401844374671370919085401033652267322413829216811923169448647834200099232501947392532101670721098723494079743253961748543242101111113738625586171815282107172408947084460621152627863405599301001764384065459079660378229713495131460017181478028093686082780034503015996899227239156156164096661387291551724402625372261349086213719349387160746481732499898151736474660201833958785773805222746274014130950488376856664724257001233398327520168472727661015121516875560613832649309988920408626631184782852727966865122646147193753698623457959903094358401417331108285160922462268368085130783823121251015605187283046953589193444157212493956230622174168692685842227012194364705363744989197331076371054364857351998887566836538522964461091428941527608035483698859142396651300856960130289629853020572717152159116748296938767135638882653965669778645949859015309793022090735728970922203665747010700200893436895790222078057514270689702248484700941923549808488082565914045739406653118063139144150235421796739568487999447527723510654235562203860357082311023143062173633488935703799870838527915350200314079209069569305212125616471209333962884093151871832593738433735338104799867528899409489660363548986294499544781327943321011365460685871040653887899741698725939423433367646316882467260861303683549557660309138553371405033976275831853751792697731630493724871880091708482537549619590720121910045163340844220356471638650863325502648853186348052149558937958177251952947850978795963003888091388571540428292525183445119033299094195453313031773008872937037613850043012049257996264177867686082158240857847097081404737082018166444096978053692039824114565661633671174024018095664133828679450226782379374783897271870716607565180340664604223900568672030426895567468229034334591241445740098619104890255088400423200952742523276056740529835488503203884708191978731046169215588582300096164126412607705443167423306143758254919244721003569314485646392774204816550602341113365663755302098356451533589865162704928878649389668164060295446444536213546138349476523764294973226894459231505573129604318434266500434172388606027583561078685165977586180565498081744163434635638813481282148178166504833945334441838631934381771319458032501352725583697736898153286008200237579033133532924778613698031372253648254217255087293199797041134762602081190253121077449533890370599426779386882068296988574313428700433809682453124801281994669104617092451813319254589731661204318897561152772353082009798084959178654634110021194362710168394786105929110668612894134169764488796992457)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [257528799168047884085933073,6302382015756552032205656406429210093934963842595415143470,769326433356217692002411848924582027516632878676194351,2476164203885642158507863913520,28382569440628759253537413022173095648238051056539034354568399889155404849,769311086250888442159503940949785700951893816510788661,6302352064107193576052388224678034910422091844687458743356,305889668929450179017225278,2080055731869835063316160683557780145878081,249920014593915945603416079047754298435,6302352064107193576053717533922314992373241068632881247302,10385792160303081305601933384135823,769333375934944580223961311500874915922809032126248092,51629088788523648864594530733448583153641195974866919352448184,6302379002505328230541324552403079437777792252204998210782,93912587015091109511027017650998885860030471746786,127827432739790442965884820599171605201679722708731726132201633915455548967356778820154607,1904778086643921363114890491635570464701679264897342979335969665528834858985207030,6302196418201679695933451036163356040345893290939958179299,20446521057618695153534568099493350,15603934664232814927624498277597767247521255958251120023425865000249248789583138403839]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 822008114572288803331008718926225088074449703167192617524024681876861618660157545842237489364345089096933297163365795536680632147662023690183388874216185128526877098824060774104005239681186935269398578058735632849862577868161201065629785039862693469671512667310488623515138610814457550849760268807532767833410659310084171344862380142106404634862909321475607523119339455542578965349486214134645154435646619814554720337047984508660921296453033479556188582473567319550731670809421892407803213033908145887976551117668754500783788534184914892037573629171101190116704670489694014189527688149046691582462302712898179998867768545791099689584395963144784059070723792315306522883975534077542225094935061487917395056133734315270246247310311543737530142506062015282179518905807796516757052633016049680075445851132719255020511643432946947771366654437537229497241762060582125339277305692181499573894020108183374185356483246567453083668485580336663274865834852876894161069397672953976283748095990343911404342929058669911069873198784551258743047128702729314304059303366900313234828481495238412000124479011433900400320347980737995807608101979545211138467682121087086432372243387689049210738658942528731901276651648235331501566572496147653424547571649142537501469963147810318143295633206816386616768345204085076426563943086146933861313525048878655100447768797568643542715935322969482736085358066819819034724829773202350324433215350534400192974318770361844886084338787860026767720719226580210034112309291290439181924113283536558633082796510518233022135806681305100629497865410773041786715732612192821219600534458943281963279105811586483370795248968632406509909358043243136742598468730403532165415557915327066111081295779911123832028508195410719108714575272984297132834265907138589534986794140704866750302082324532750801050992181607883875355227309360626223901873073331588285386421634442830068979369973529605485379517172632462930994587414691771295938886335066982660233662780473331025986242288954169893737082497435044633182930430035984306681067324114218307281400150037794468019829449642283171606509911405240733175783755602526505994785733468249037475648633720982310205696104119072519939684913434822303314711166028131611501773038247942014003254233368634704498855842085009134727197883853490549488902164128794133175782975524904676421284825043630544349516057539201861051923673937082396078667418313549789015859798440582763777057775686388459812533259334451768886401556874445520094380197815129815511781733310655110648847933055016853656176430283225322925347909235347246243458943862131492800610624464765804936276489835348369854871349944572897775089491918466332126419173459318236327877084525444817616815126293456562879154010593488325791616858459380487908214087197562668198630622450170142948254120102282259376998794636625568035299901919000405323124625622037462255229)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769311086206259728507501367001000686806750286496675476,29856974723799011426673701659522709,6302379018949095109120614515556939559412397475309416625814,6302322143150886096085692673573798709670437686543985686167,769333374329263700017251532275770222280553186116515687,769330085950585153326869816152626341842359669818144617,93912765421052697756012149936006404527294418007917,769333376648568426577103521224876309809459125453862766,51628868219914339391673709750594925606545840780865516080478064,3644650234838872595242509940594,31436620992189586913139,22828264205644878294782911788945808902044091595048097673255056483719226167729732204405,93910044702912564515075848040824337444040761882488,295005499576070600296904602,6302295194155437138134084409442494936738704583591179237279,6302379022968715086614842119224216002674565863152522016676,6302307166776850142001089004955542677009325742314942117838,422940675228088782529056363742475412005188506450402299196118153169,51629088944183073447025923440022402529100868042248067663280082,3464669121773251742699306287350049608810814645322884454800219926968277,6302196418201679695933451279621649126185604538867278690267,3783299521304600310704133355484,304677643588342438729562078,37488251950855257372640,220050179884031031414601697,769330085950585153326707546957767933401061672363505634,302259497341767511475599332,3464669121170502838566578738058241874465051266873723058100517434701797,33507709397909322960942432741177318,249917580774117165003100735619352639463,93912765731393539863555601006515513107167879378921,6302307177007584637992649679890903608335681021966562899950,32026826679974988855279,422941679686903229943329704999622827524500589179959288598036396017,6302381995660681484230501033549615632980494793602116106227,93912364007639124367064797151486658853870446589940,28383405299353227739678431723163797929831451252295494914181626427103000567,3464754696045928097537046863067192344972240059248928351514811211986941,15603942081258905996026734823367349040096305613508966194551246465909725058375269922815]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 195143008861680862999705408881362325555313393614257371100470376046124774819265160267935462934567776472424217565716693114985691736288491496690262319631965450044806265942947009206621668116091188482094316341060810001655278931955866630643539327426532182241027949852075654368471511893317545233243781457356593266183874107972907366171161666782259860693557896188179580236605859645380444589365878384525301081159250738589225488803413040907108906023447921798284752291673783287981899069398586714424650270973777545925651697223220022809277412238670065905893523076101807277667201420410271368931754798703526901683479159461846115786620061463386799422820452583859214759817933158208446218309286268739173210862116942326158313827450721849858332664201148334993941927656765585993581088690296403979012319985006520409750047027413007351413995379147318593470273273160507988849436808552726876324102375912687817386437138705952270303737555036255229765532033269535913848310532696634209592614780322676248599233498715940620700300298350708269294845234846969845279072016626851477315464233142373046875446021564205026191671815836564807941443541256439654531515248490385372033473950047513462562926740566780967871396823885224352952244127115918623593149132207505059459773608336891636712554641024347684781420934399743236284776627517408327751312381178814719396556148620415666606262057362695972982086192453246531187245355239383785426994321248464889856626367299155820784543798764552062514298712428624225318370743223016233522165109828893665626113537515737382166728183336979160029149853455068310454916023168606778850136077808573251448681473932605064460790057737805686258923675875997056377844299833767584843469492925352308273758176746347536524574706484967370365768714051225714960337265712019962538312546350546257405255763716224855717312144482602984387198359570466402976764876163606483515942504236641937794298690925256684135520329353318640748360968353158882582458457827484622434971190823063336268351536702763784897332556714280282022397013722190361124271869618544946471651696761899796740596711521683720941436475156762153850797607769678754013027070802108900257733742074796478598199833032538592792366038433657501574100158819181182326498229520265741705547216827309285413646178734003916180164621658773149329110181831308041760131829006856399147771028732265060951679969123255594852032791753378286476089521329653425318768846249955264822040047850563506589601344311526348513051119798643395237329822403323945758532376715202568903471169123798450447929818928187308906048159354774641583079460418311520115523174555901638296166859944679135267437384261686427582545710708197697368821231477485409828264155747732022285843437622704134288971995432408872180588583494323047404835333980366252328734661559272859838497925543438316792927673831821328148845739939242389090032552635846215883739495952659316781818247111753264919180780158873278061550122393604929511259431080954190547319158973872656740855838271225293078779266726492305362493)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1047131989251136776332731060294580375284551075898432868309175558987944406201130608042479237144,257532193476997654453532770,17850630121091625162952507038218341,10385792183277394244725372342646887,6302307166776894770716070316724253948158967310377708435564,6302382017585882188067035927642417178524535763525870827630,3464669121170502838566578738118136223827958955813196485671585217132655,26861594224124881778801,6302196418567278118170656771157325658009392295119976413300,25151356591633120091309050243627127,769326433490071163854432202912535063095993222334527608,769311086206259728507501347187911297071920231297595513,769311086206259728507501347187909672533451648411646074,3070196483124643542324197963900,11463938844615613953982790240510281166261336191,4209147265975529168691776632961,51628500394053806461066450652157643067039612603736288392394882,696981374021673524558879597248357961185413,302259497323739918826584202,226095842036003434733648011,769330085950579705485685573993360567913370330596653196,769311086206259728507501357097476388026988166040729793,46493628061102408174999082067393153186171149302609886629811243306001381571,6302370023039402306616082256022798342155516695669252569285,769332278203052038716826322515847835813028972845086918,310731423892980938812471495,1263255766827695813455123735332400299161800,769324605319439714599742310166768168910095659773999306,3525793483219680904740319934668,26043812393671330495384355800758484,46935339827297004257394906442221863990301690716654119842352513560075319509,2786653345415634557468617161736548938237804149786144735504766899068771784222587094,2773092081736095763897082099928,769324239944030381874012759245561613441128773220317401,29856974740725743968921741038106842,2069063686151285674116052659822456345737437,769333008953854367291521981355771706899175849690347742,769311086206259728507501396711561777878497355017500895,769324606791316123615268350542664309309405455176710374,5709671412661667801437751461716731398862977258,93912810022543094817258433007443184134343355545860,93912765421052697756012149936007125226380099598598,6302364044036293183425196985267740965636110005428993112328,4159609104842698049088287553801,3464767860081994249540737006687086323427063467847028734141716499806477,1938474340153106203218856338256224802453775,6302196418201679695933451036163356045068331831403641616657,18823967907037105192126463755958547,51628623008655179436441614379836770938048945443637787819948308,422933242330383647285959318610625633929882147562835064237731232021,190000304965569710097150270468944058325378513439740406050663273839120209263592348291217697,422933242330383647285959318610625228816534578475796271740785834275,422945496434588316120844455834916600484249470390052565816351930663,6302196418201679695933451117342559213338755128573578983803,769333375801140109032777572651660606521134631015954812,769324239944030381874012759245561170791357185531328895,93912765421052697756012149936302345189153490352513,15603482563065540437888071840019135040844341756531007329820019328663007526133135358339,33131847133716077672383567901518433736687156934929154016194925955726326152,51627593057908160069086832217884203350420984162428967602895282,51627593057908160069086833547274547576491077562925227330255301,2476177507677936498795610749382,93910981361436815306160834333871226659477120268749,51629064436213521892638958990844366817027689824096426061478398,16949949425925289693450393185311397308332947967]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1036940388709803941473357300990156188454109056817125409549164931654106093732924487540888185554953171249151026079234308058204742401346489299202485086815078227632614089092799321424214007114573115721588707530009502953508065925686180187846363981966837862451738612071528483228745158510263982281402978192580122147505656748952424816092150498898246031300650782003641103748216981288176173133583681569213403768965701197586653381665257503506958201017963107481938209774205710421435877577650228493542877581984060023016821788882359644467296252334400775508346343364640557661595152026426948770522858278041576592475354460043568721576901907894083566029146291866584935265278870448557952320427054594741457742676299424943690348389506629284268595980375851725921558944164499787659261766061047590645160815032325473139474083875101709272363908374938766950777323165499322239560607133248534190136414662101816995507326969812628649254927619885578486626780855369215117073855521469884171852600729557206968801500465173738596961283481711144454547089051309683791585107458217333837206270708142592124455005346646973494533386408626728614568770038416652701603218976263377608969950904903757771694399053525159409108494297671335540522888221529059059429658374353165843003012163843288088525803944247573266528547215632811661499969877042123684456984842670478971095861719149205520144385458030654822298932569428270757882779967899436809055202894828809764824026135039142817739865396083843913312206417511418635308191488971535590371106241973723613994995178193089817960885563938808759138772250817272566737845387168483896576559302809639586427854575772148433016868970531024085523744497519810498832866809346254195534615289085961654680082158596344829005414609781309426868085297196117849064634736314837610009569939683828689981829667666198704533477804656624195935485832367474672966069901809431380776504886750105999241772196245004451141385068480674051422469700841169161481401346545866438683065400160757665479074200011909175923326479667596769975416648252299686458908751826097041238771297580744922335112180246443652097214115904494574515145779855869132982684966147143801207838478544138710606664140985622377300227656355795718846721987629835873418143652458977487911615075090344561732129517433775661171818270406379612147121190474228040652185175677937706832188464941565053701630092690860837231645908572518626995873205583880949604120953902806227930207494015647669795909145856191566878876733795852300729685288751736729763606558499780071985262289332795216826202657600741450338801041295981852213635100843810960197355187765453649234855177809526391073689209098830804487035024497207098969824568721418232205545152449030551940239202256080750935949246260226300173187068625656023188886642902691629270775498673049265916141353512621030580833841119164098739354706221697890239651517139121344713622761229900972192740679346388043904294061284006459944144322288179179980531311515014942009858388914265201683610980695021552967134909228801875542489957314491770766068544504702484419932544958381474302521736284860968263724345471073415214980972)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11463628503773506410531720027342363151872309901,769333008953854367291521981354557911265376085684271758,93910044702912564515075848040676763506844248586898,10385792145794495298304341807741591,51628279630878437273699554731304065982848946571763468182239896,70271838260780558519384257959584840450053005332401196950837803410972074745521727740959755027702856365,6302280236051777489460981242715614897038220818185633151664,6302322146073666248957314442666856902315645227752991505075,4799293439995144267098014644808112861721276286568632774713637270534836,4583613866657939148740678524111971766419022118220763398074047466322625,696978714916476435574042902420484956928711,3070237586602510439711037307593,10142403264407829938674408676047563,33131847133716077672383567901518433736687156875506823204677058131393657548,769333739704694814137615261222142366147329353097427661,93910044702912564515075848039642682947421669898958,769331547452217036388603777669724604560295746555820751,769324239944030381874012759245559989893342158534949584,769322778442393050971094555560727273538264908564478673,93910044702912564515075848039642863091406764718802,769311086206259728507907114228271106454535525937134291,769311086206259728507501396711561186934019115046615764,6302196418201679695933451036163393524129905111944370633429,340167645458976599118963964093225268943496728552309638049935526152826468121302,93910936759946418244914544007108047421024555514583,93910044702912564515075848041414633228009846291161,93912720819562300694765866864569859204181784476378,93910936759946418244914544007108047421024555514587,769311086206259728507501347187911297071929028733319900,276875449312742271936805597,769332279139694228085101616278654869093793927569619838,769311086206259728507501347140754482216945980087221204,93910981361436815306160827078545187256670054792149,769327164597587414283620192123407308265151269803342811,769324606746714633218207104259592872043383256861588475,28383391796349459398162939361858409328805024099086845201192339832468585470,6302381995660859917415344219902079703422309432583825669119]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1670742403834198339191883129022820478335217142089598772711180447684066567354782344925993270153890688479038539575281140798556739326293035354162085643143409537222486693615144541720634972144350646819940386542751470431052964880561784235100105583475600135704990828897327206458785125274942967372098199015445340480028076679996411962136225908265632174980989696212379046238820754580758725150317646759709287719348608761630643792734351852470321590208340435185803932912900341282440093593438437115060798492893426197098507999050426748797674633042618665623920441684324254206185485683519562689328651460644970665319760349009983818247590477800389562601208781921139648428023150487897781647485565282492582377969471428029600772943963167361404389376477490987476774481761326379581353194517251311758632711434752168902444650507534153942771227684456602031867255401332868331786130948169497366524366740374601309545390644818139099343464428617596176983368616719946228444189862188366148510899907402538525284777935990188688836795272759061377086440473126066085883910091387113222737985934648231311098120647681021342022215337409308666139331955641264274168511664043426398488581292708332172355960413401165777634495250670681002241734074833209029102645070545934855538085895939869866127974279188000095805231534261261836270903475313268786593304004075307888625393792748041454450022726863425368178068233185823509531844397854507047901400638058513403549290842526128316997839229307114103967528187333619366659054668091941791588212998535442856641608165362914324759055753987776500334868872912911352822516609107721953402786553902585462834415713484290564173039772016041908137830916750506094911871430487780950705960915338830329448348472898932697180349940635222206462787549101831135188942458213302293464372646109393549288443612807852499377253890569397752143698208201638093642606620473737436387010840984091529466741208740989997638156013893360953371834584511048999310619014622066456528546750344556348133024261408956795908764714559619686364531715693397446125209434756148561916103562088466949937096659826486909720548873743069286335948964381296983703868005775618768643121317267168775588198596520640971536615253198293814733322368926734797704302696108838995974519850638022039007210239778061734632604417788624867686938242728539326869086413196225880427011077899326007916486239114152725658154127853309850765299052310315775830752685127310501435993510085181590762326937644421688120524328333156704314030367625657843018541851329271553990105057159974387545910718077658310203867553747084276977297513181745905750812447708610290420239140187974571239762329186212908775173725413641598581775756663160066634024585562629888455075555201559691586044696811141010466208640040298263311950786531584113805701428261780327867282559675511493225789520175505445016219557553371953207651829043354931947293417855973280347913978582856833681744262499584313596758431856772259027505176448223404)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [299844892401541805330185396,6302307166776894770716070316724264830262303330710435675317,4090296557361977900505666108598,83086567591551385888401228096664124599,510158040362631781228109533423664878516359385519476578841560562874,93912676218071903633519583793133548244174319664316,769311086384692913350687739234629596056935119317122238,769311086384692913350687729331109281791907318633610432,769311086206259728507501347140754187051011009062124739,769311086206259728507501347157686527367378081590557892,769311086206259728507501347140754482343048968676850885,769311086206259728507501347140757728825868761906789574,769311086206259728507501347140753006279230908023946439,769311086206259728507501347157686527403424470795566280,769311086206259728507501347140751825687610188464897225,769311086206259728507501347140754482018756806935624906,769311086206259728507501347140759204385239676580838603,470665930986922836216390273042287330076743083824342418190766652620,769311086206259728507501347157686527943909202638159053,769311086206259728507501347140759205286062959369665742,769311086206259728507501347140757728645713777669160143,628634368489758616263267314567794196143483864515969130028651003089,460792903642995599963460457946943227304362377532135835586087501010,42187652886250576548353048503534986228731734431373274291463952998517750995,510158040362631781228109533423663742196342044997407602648445402324,3855695306644871874284669116762417810584996140266169166695643103149270,3464669121170502838566578738139914291984187655718027379509876956642519,3464669121170502838566578738139919612790680649835267769413287080148184,5675491706677540060424692635136246205667302653738024394242035616005338,127823729156632907267179084508615768467352426257132918494772407103020557397598950371671264,3464669121170502838566578738139919613034346905960291336111260923739361,4179214666650679551820673297806656703280035054054124102778089710075107,1904721992561711479234383769461748995588228734799218206963485732741754704462920932,3464669121170502838566578738139919612790680641371311112397015163878631,8578105256442939272385773676707133844000611002490380487162817799190927092959195280878876346170600,510158040362631781228109533423664391738536151581968116464801660138,769324605319439714599742369602403658706552419461119214,20447125229180773277023391446383856,93912765421052697756012149936007125226380099599603,769321317877414244318967436854933459111036154675477748,42187652886250576548353048503534986228731734431361185918729558634913873203,769311086206259728507501347154060931400896827184397719,28382569440628759253537413022753018487188999788571372649037581994498997714,6302310159932203395690265486032717962237440502058609556990,6302196418201679695933451035856346916506149168136668331519]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 7648807558547394690471224051633954338505327463126448817596764999981254981257079741231428190949483932851980990506293284287066060365740145416453590677371159497215045243106277482314020868374145882686285419067234531603027903246325821604236502275267409868781064202059621242848783625337841194783451413313842199121865118277902372089010463921212022335757752963613692437511838080252369614328575697324122116908494892742368517646278718363498489093331482373672112596999175288430491720562697554163864401402096809089706400701146538065541849832687615652462568989632604643902080879565274505357030416881551654839645393830724453347337105968517860420747909553576386304170131574196811756373175356382479972849023666102981753840113744299983272909106008623468511217737821469896244239418074749239867597496663378867580081718524542074921404651770163145596965838555210720334809931902352231326167137342629688902972360133651554003739866347797869930498433036080889582619158361255358967173098983646923182442672783056949007412501101825352193976410913758660065826989881865957063121372623622518941855160288669199122904035799067032545277797502662052009285418351304601399464750176065480803666577249839652565594326457790284230703067713358217984078028885245165803198060250988067462797994399441771747074242846579585437014086555166845831203701677896858033779401423767906490092277925309795031911632368931012943384712816843738703284385679255815751779001174547882614655785325494842257176176029875210655389052574065314132857231829450463175300517113027136645785640126014864916346184630440673824529403870106576038505748388937021209003375577782100971227426206347010698490503180985013700159974788735616148106392692102211660687370964923585179656685972589883472928594620709598393284446866584122709713475459177798274450866124962767833365704134106015407205389203228599549554609336463367924671546403444205100083496801468130631081783311381727510581811148970849891673622674902709305553983424338055061749277228019886640024973877843234243999767491119418112348063440827502803722487590884860148766550680204605317019608840240027674655977693804543936526070639777106587762616544464787510424510592516468625250223208780340535267375051000000029113976491787748639720636312526343940550319868134700390077238953011219931168081755558460518170484255759272088933236474231204783755979918300481623991431635505121983224373993705929198952601594733853399559112227330945228064804710470882322774246333899834361645736152985448872917191536224443669734700651693575925651611259488024110404557078709247794361622847586074795570997528198946927827484129291855072278392174843825686387592130250489819776923049795687462168187351555325139835520011508097380687787170392763357037989924687565581505560397816525397666752166136180971824301305981020412688031503095488160489251668358791926737914791875838520630651211350803244332792528948743140704917943216943217035465073512196080017564757036343673210460570166973323997535799829297417883403416287420422275973846709802708520091340298327467167809101211847002188329190304779661393193809)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11463628503773506410531719731401694695730200342,93910044702912564515075848045399129947931109244700,11463628503773506410531719731527925227668651810,769323143817802383696824106481937371574956181530361636,11463802731668845578597404890667308458976755573,3464723423825377853563444970169551899275801356071789620987368115027849,769311086206259728507501347187909673452282733445529483,3464723423825377853563444970169551899275791446506403517913098949509015,422933242330383647285959318619931041860344925191198580068800315309,28383014287977495376391741195628969140922543327401215359902509646155628543]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 188323872481247865963523077039182000366747486173761011913646306029726650133337527698340957169964504637650671145289361430716513897462689418362698852531484683230482486424514504250844979263323352637578351609069350450829124357905466949241313627007980455840277420670783144367663935909656477680824260685308067541599503479470929266003544993145781073476746386255910538800064923895887621372790330658823780695548966601960110407930328819791219103857156382153974694485241224190826212983959331725181694293918632021347691161004852921473303692354104755437388496644449124198334558910158009012315559927073349255834768440564362791641503184928016055105054065120765216257344279342797501674668300565429973028181447411398199019785041662857135032129399599812258235730138712583565072993381897091831143940001412024698838468002390712690426960004350289220555842254859247262818691595810682338534451686332922449403022640841679550904440973494516110072262111666442154907694471857024943222552181595181133943552094849988350684894469446493435407071012441494599779068731404496109348604065524634398184428001398363388851531311351614259071000072320645494948175992468030024055285533450680982439099765298949113131672239069099751962357088000848611503439926443849264974171939518995055024670712654939616377772517185591184409026880861956583107681852538582799373703207693096933790761335740080682963456689688642056186588986060151349525562317752673204340667729380900112483227382291632669897032271236429104069000422811934713867460703686762188889939081307629246541747654469962609888056930205496550776931453938015427061758275388853691083048935520171346205349106178654386985092836524336602261672697269545704130999159261190681259800325694964697877953184032862949029521740645410047662286771932746343610152552643816784899679889910814535852953136695837819524287323640386423444177696635030682052069333699168297230969405880068843566064137732421548336175834211892858672796218021609653933746081697621369345057806731371134530205114517241104156851799931248285428544673443636328638267198329963908686594077848675864104884960311606463425166428086770909117567827537254595687112557890452169805551356154972571586809879442028505045688800286134643997095709899554757819743974957644160091590048694403973201584681639480744281942437607355453085119277718638038945412895094448534835464152131890987662536621985266650120785013333017759390287433518514758340417066839346994290347857555472463225909363321142854439824241534913891906360087751652714644976152660463340755591802979458175885489669044372298760148035907908794441202285738229385182608782870841303871466152028527066214590544333733926158622797030652466188860504239531174739547897593395767321941235637981301863264876550591710792544689862781517355393340692556159869331607113193132691462272004753314632134076498142701998049557625247509704095529760265286657021880844423717700011604765485)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1399368713839539356754360318774618518470678]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 23 s24 16384 (Replay.Compact.unpack 23 16384 4247215713149325116867901670546398598475183712924183176068161625966611811125039309330620547711156507118585866029091061293)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853624426903710051595484444625782747950104133041233892212736 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16406
  rw [show get s25 16406 = 231584178474632390853624426903710051595484444625782747950104133041233892212736 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have bit9 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853624426903710051595484444625782747950104133041233892212736 : Nat).testBit i → i=40 ∨ i=45 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853624426903710051595484444625782747950104133041233892212736 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853624426903710051595484444625782747950104133041233892212736 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853624426903710051595484444625782747950104133041233892212736 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
