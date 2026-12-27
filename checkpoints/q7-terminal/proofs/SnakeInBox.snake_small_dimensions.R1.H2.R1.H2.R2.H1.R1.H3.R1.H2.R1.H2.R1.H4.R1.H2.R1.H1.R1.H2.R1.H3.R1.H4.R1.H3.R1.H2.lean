import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 20341569134595))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 6198790635083801870468) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 95118293082253)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (leaf 112711552966797))) (.fork (.fork (leaf 7527046280383705464964) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46730922074131)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 46730922074117)) (.fork (leaf 83418980840616371454885892) (leaf 99516339626131))) (.fork (.fork (leaf 117110136283283) (leaf 99516339626117)) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (leaf 47832447000599))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (leaf 118208171532435))))) (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 31338296188951) (leaf 48932092846103))) (.fork (.fork (leaf 31338296188949) (leaf 48932092911641)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 1269787) (leaf 32437539397651)) (.fork (leaf 50031738724379) (.fork (leaf 32437673615379) (leaf 50031738740763)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120407060603027) (leaf 120409073885339)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))))) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 121506572230805) (leaf 88521223348365))) (.fork (.fork (leaf 121506572181645) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)))) (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 52228882882575) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 105014166282395) (leaf 105014166282391))) (.fork (.fork (leaf 122608365609119) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631633) (leaf 123705863954589)))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863938193)) (.fork (leaf 8265006124671624741008) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23642117529603)) (.fork (leaf 94019318472835) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 99517145063587) (leaf 99517413499043)))) (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 30239321546787))) (.fork (.fork (leaf 30239724216359) (leaf 56628540153895)) (.fork (leaf 30239724199971) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 127005338427555) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707362447494) (leaf 1384489))) (.fork (.fork (leaf 22542605918217) (leaf 26940786663433)) (.fork (leaf 57727112241161) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 6789194545579406164104) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291)))) (.fork (.fork (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129205167055019)))))) (.fork (.fork (.fork (.fork (leaf 129205167022243) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 59926403964965) (leaf 59926403964941)))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 130304007577771) (.fork (leaf 95119232770189) (leaf 130303739125925)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 97318390243469)) (.fork (leaf 103915460010125) (leaf 130303739076749))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349415) (leaf 61026184060971))) (.fork (.fork (leaf 61026184060967) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015240155307)) (.fork (leaf 105015240155303) (leaf 131404458746027))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 35737416622121) (leaf 26941189333009)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737416572945) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 132503030849681))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497287824)))) (.fork (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133603213615283))))) (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 101716973740181)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 35737953443865) (leaf 136901614280873)) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 138001528610987) (leaf 102816351084699))))) (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 68723839311931) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 103916399665325)) (.fork (leaf 103916399665309) (.fork (leaf 139100906021045) (leaf 103916399599773)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139100906021021) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905971869))) (.fork (.fork (leaf 139100905906333) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527)))))) (.fork (.fork (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705567))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 105015911243935)))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (leaf 9371810785588751548590))) (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)) (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 5302198343) (leaf 5839069255)) (.fork (leaf 4899528711) (leaf 5839118407)))) (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 57729259986953)))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 114912455614601) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (.fork (leaf 6107553867) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 114912724082885) (leaf 121510062301387)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 53331750363153)) (.fork (leaf 101553901283135817486237712) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))) (.fork (.fork (.fork (leaf 8855446076609906966672) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (leaf 119311307530437)))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031)))))) (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 135804653068487) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 103972048106303450790821912)) (.fork (leaf 136903762043093) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 138003542139083) (leaf 122610245001371))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755)))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 123709890977949) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 140202833862875) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690051105) (leaf 53332555800657))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 141302345490593)) (.fork (leaf 8302034753247350751392) (leaf 63228831637603))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 8634112179769926238370)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 125909316706469)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706081079461) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455)))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 65428391780423)) (.fork (leaf 61029808136231) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 57731273498665) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 132506789159081)) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 130307900137643) (.fork (leaf 131407411765419) (leaf 129207851638955)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 1957999)) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762097385646) (leaf 141303419363565)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (leaf 141303419347121))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083)))) (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))))) (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (leaf 65428660084791)))) (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 141303956299961)) (.fork (leaf 141303956283625) (.fork (leaf 141303956185305) (leaf 141303956185273)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))))) (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224653533))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 141304358985967) (leaf 141304358887615))) (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808577)) (.fork (leaf 70927023611969) (leaf 70926889590849))) (.fork (.fork (leaf 70926889394241) (leaf 141304359002361)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304224751857)))))) (.fork (.fork (.fork (.fork (leaf 141304224751841) (leaf 141303956250849)) (.fork (leaf 9482770506746634698944) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3490053) (leaf 3514795)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3178765)) (.fork (leaf 3326221) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3260687)) (.fork (leaf 3326223) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3277077) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))))) (.fork (.fork (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3391773) (leaf 3359007)) (.fork (leaf 3440927) (leaf 3490079)))) (.fork (.fork (.fork (leaf 3522847) (leaf 3424553)) (.fork (leaf 3195179) (leaf 3326251))) (.fork (.fork (leaf 3391789) (leaf 3457325)) (.fork (leaf 3359023) (.fork (leaf 3440943) (leaf 3457327)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3473719))) (.fork (.fork (leaf 3506487) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (.fork (leaf 3473723) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3195205) (leaf 3227973))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3293511)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3539273)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3244369) (leaf 3391829)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3539287)) (.fork (leaf 3227993) (leaf 3178845))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3342687)))) (.fork (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3211625))))) (.fork (.fork (.fork (.fork (leaf 3309929) (leaf 3178861)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3506559)))) (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1105931))) (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279)))))) (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 12482723847)))) (.fork (.fork (.fork (leaf 12483354682) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301927012)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 1695755))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416))) (.fork (.fork (leaf 102264245534736) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336))))) (.fork (.fork (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 100066161770526))) (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 102266124582956) (leaf 11543371820)))) (.fork (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 100067235512366))))) (.fork (.fork (.fork (.fork (leaf 102266258800686) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (.fork (leaf 138550679928886) (leaf 139650191573046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))) (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16912449615) (leaf 16913129596)))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 0 [18, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 60] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 0 [38, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 51] (by decide)),⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 1 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 3 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 42 5 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81366276542479,46182978195472,81367350284305,151736094461970,81369497767955,151738241945620,362875617185813,327692318838806,362876690927639,362878838411288,433247582588953,433251877556250,50583172648989,59379265671198,59379802542111,332092513292320,464033908625442,340889143185443,464035519238180,94568470122534,376077273894951,499224186818600,21208797225,23356280874,19596021803,23356477484,27651706925,23354118190,27649085487,55572729905,57720213554,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,230917039886394,160547220000827,230917037920316,459649822396477,477242008440894,459649820430400,24430219329,398961164933269543421546563,55572860996,63089053765,55033827398,63089119303,63089512520,63086891081,34536232497912903700555,178141553659980,204529834561613,239718501879886,204529832726607,459650896138320,486040249208913,486039175204946,521223547293779,450852653797460,521227842523221,486039173369942,521223545458775,21745864793,25503961179,29798928477,21206896735,56109797473,59867893859,64162861157,55570829415,208931102888040,208930563919977,477245765029994,490439906529387,543218612277356,208932176760941,204533591281774,208931637792879,490441517404272,486042933760113,552014168559730,490440978436211,552013629591668,34536448719079703908469,244119770468470,261713567125623,244119231500408,244120844341370,239722258862203,244120305373308,521231599505533,525629646016638,516831405510783,552017925083264,31947657345,33021399170,31410196611,31409672324,31408623749,33021464710,31946543239,31945494664,33020809353,33020285066,33019236491,22281818252,66311590029,67385331854,65774129295,65773605008,65772556433,67385397394,66311000211,66310475924,66309427349,67384742038,67384217751,67383169176,60941766809,60940718234,56645750939,302267762492004626020765852,274910391472285,274909317206174,274909316681887,257312835670176,556419732115617,547622564827298,547622564303011,547622563254436,556418657849509,556418657325222,556418656276647,538822176313512,538822175264937,538817880297642,279308438048939,279307900653740,279307900129453,279307899080878,261711418069167,261707123101872,560817778692273,547623101763762,547623101239475,279309511921844,274910928015541,274910927491254,274910926442679,279308974002360,279308972953785,270508584964282,270504289996987,556420268658876,556420268134589,556420267086014,560818315169983,560818314645696,560818313597121,552017925607618,552013630640323,218839483159155665702949062,379611858025047785011482824,25962752060549764190518612958613706,2317670402008590994683928187085,33946116849130403926224,35421892403824187412691,295012731564574974149791957,2525699939344351588941450088663,218841106616742743149580508,27451673835331179581663,275661800586142430563799264,3367337155829698736959615799521,25962752021863695240977312612389090,311907879299243541086212324,23909610725211147210981,2416152807,4026765545,6174249194,10469216491,36780085485,38390698223,40538181873,44833149171,3490025717,4026896631,7248122105,11543089403,37853958397,38390829311,41612054785,45907022083,129757137703172,120959970414853,120959969890566,129756063437063,129756062912776,411265941475593,398071264547082,398071264022795,411265404080396,411265403556109,391704363136410020340699406,31289353326164871090447,33650536567599693697296,33650680691583862575377,394124871286943072905269522,33945864629959086248211,191337842970900,200133935993109,186939257491734,472847183614231,481643276636440,468448598135065,481643813507354,472846644646171,481642737668380,226526510551325,508035851194654,516831944216863,503637265715488,508035312226594,25962752060549764190503219527389476,2525699939344351588937154498853,2525699939344351588937154597158,25962752060549764262585005237047592,2337514919485463383937099796779,2476167837747515523381427867948,110874169645,86178107694,26714110299565811962160,2476177510334501902959958921522,220047817025446136090661171,379619974628471217820340533,257527913381994995692802359,276870726549865660946780473,3109892780192054758674024436026,111947911484,110876397885,114094936382,461828554846805744978694464,473913975381508598435877185,2476177510334555939557612818754,494455678061052546466844996,2060145022143449308805405741381,116243075398,301056917940763964056211784,291385511383846930658562378,461828554846805749273661772,33650536567599694778701,3268312835528038054057002471759,126291426936989628764777006963582243156,113023684950,110874038616,1709784646780773366659653855012440492937565,102284431710,3773395991840173693419877044575,696981374102783336584288512231770890441056,113021522276,110337495397,696979375635865440794415236090395668844903,478750269027835068952154472,484784271504135513069195626,696981374102783342633197795423551758405998,696981373615926277934134157719443315626351,2198811231504886504404969623920,162185370026511246986551563982979010929,113022505330,27747218134252147839348,3783299521305122794240196153717,470287788290532664729211258,8600633083084023788327799076557181,36750364151517326020990,67797605706495997883648211980384342402,604411275099286884482646306721391148405123,3070244840157428127491185906052,302266581756288517379789192,105505788297,70456386216624327301416111297609929098,111948763531,111950074252,3783299521305122734857978089869,3525801946881099906468214346126,114095001999,102820974993,98525090195,2466266734841771506305476989333,297430878405763610013012374,3169281252668854067275066937751,696981374102783336584288512231770889916825,207959003208440487017451931,302266581756288516842918300,304684728327017044555895198,37488324078818037895587,307100217846256132972482981,24339961175909654795021939850645927,24501695552863879513411458949484969,23203690671332491853376231406244267,25151356598886822673028004585443756,25151356598886822673028006196384173,36749643318274314441142,86177976759,3080073407070967122474071757240,70456386216624323759461067773664432573,111946928574,115170382271,461828554846790351815905729,30830520495764186554687255288385987,479948568225676996370371013,4288379048182891887777912721862,250273620792726850219020744,250275687080264684822008268,2198847504150262057652930253262,479958604479581744309408208,400169500385016218778800593,70457359891139638563532955323616924116,110873776597,18287738184345493657373514145228260084519866846,115168023007,308312981975986514648044000,250275686593869301421117921,25475914766627096899847914417197538,22717170333583424789525594194350563,25151445798269497118827035401425381,696981374102783355927101626065835537732070,195868859424670205243167207,268409573888093159636570600,25151356598887265412911171535933930,268405146651490075718423019,116242878956,3763492480676610742045980365293,3783299521305122734856098255343,3783299521305122741453168022000,2050247543801734959974629413363,85080734083956028483959120700346536437,3367345621852282965716307153398,295011403236850093464883703,25962752021863695313052498836361720,763330256309004256784587321665451613837590182122263039]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 126214351023135932948280376737011737366732622975388611954549073637306194300379460616721061204848653218705549576645055182530817108456371585207224934987894199296701586136671522503664469060530924819033718227197001140637395184559452986287463287770710999797434246079010217395436008082032659584422637344202075077690309668239616520550167286861111752146451372005979238058248982587396693398244831297541356163993638991272429576480645470077567408041586835513746560319432389666557299178591005328820363912361047350257819164202204344100222206297878737904952732428369798255300004957256627708035125879956405884767159805166019839007651204003679608555070961307670204713407496844645017306618189060191910199929752019159811839442079022532158407150221295286936696991068222595400250920947344007845739056330240005400463738686356900234955232999606782842600028272833545403029835478423709222159327117915455094929638240451075680180708793548560985953589030021658034417011638599106763068427164178254518037205368909255050790035767093516218519528704483072979422685492331264999625789616264815593424565548247509905329789816110375723950049765579194762792116536869683539647273877489028734688208378747665075095776136950252442875690957209675456276094175435428105569625956059628711677664303836534349945322224403882551961563150173943156128719036514105831711778277787953043751531409303586032843867351894557166819971349282100248044588156647513030753504406768680281643897305865452875537714381469430169483524167658882208678736070930422838457116979267582281751231905714848057372763184525433845903802541911450864137462368527392463853622553768581521183492405795997891684832620972253054336459876743771273307369272733323743739299895976771177648474878304514928349312481190104818597382375292992513561317985131875975034350636631513215906022508549716486480648452347678890389500484578680611171828536570832972690599645461855842830122803431299993329325158454829344368298488052861556089300862572000103381598619531335422890608465885776147434929139985352931736046568439539827955550250031103539762424230794567384950758449824096026591531182611309707708630874748093472841101150554242077307476604380794829381371058320193158175484054848714951376180403962994918885478480235551832695091924361015571075813963819931325914989026477817906735510118174301985789873502109481564192986022595859831458074180624676290215366067732268587674801845074871346531463706118664885685487870164994620149417942709147260112466314144714747518780695994680842767815519227982935644715524062871668287100396702305601834650723493779638022030942706185394951769711505721782289157662408033432760162217265611740702083866887808434683836691631616988099348112056097430058868334860821701522015370007553026930501098392475721638250665417866799206053105895014263410228787964064249146248215429765380551289655111329301022872309698196274157397452442703562596568915318849931041947559411633313360655839419533443390615819644494643681604179923920992853290524887435571479303886016285616851907272875055076389256547571044672645524767114586497393837405120573604067261422592979112385911035744772959792066006987370948247990198386502225513225376262454473587414115250142437644111186549426316208963417844311112454007496843471368330992600743133882634796341107818435595560337116934847082383138209613343793018227033354786119218342497683475406000186161223906445205489118801979373703302220218813570507537852416991888391356870122025798482125461031634325182929356777280790715325217672997043766551863637043902426389731455049112021145663666099883605288298261831331593468740431689726478121903118516526676304280371602613444247275031180341904928720155954660444335896420448365799064319824699134885885841352034217306492870400648915916786223199692710334671698815126363038655612583421394722681036837873151722242535918798463616882263311186813670202417920609745531408777952252346967444162794097713331814597985616448817142317417568543772057263737098287092727147415219647290428687229232208605514282677006050656041967319328211307182604108344988685884642198515677125802357102127006135984564059924418700476920006340468127310380615716322261125539016047707075944954521432407539501893726099159413857654375798061244190142637188077065751410779879888028735091093671105405157843110174193657660115254319122207123834808803515628472357607362789378)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962752060549764298615998862889477,253892933046530587658666959617190629894,102821302791,696979375635865440794415236090395400507913,36749283285420354081294,3783299521305122770042350047759,4288379048182891887775764714001,31289353326164871647762,167499523096797569858989167893114950168,22717170344465971189690463112794651,3763492480381300654491941311005,111947452958,3179160593728676871368181158432,162184964378319173067663356096038965793,113021063714,86177518115,252574172012143963326764137239027782197,374776154674522877107835477,3070166259093691429063660081750,30551086949545167262390,3109852885197285618142229107393,257527913670278155382723289,7847146502244847203005018206610532668029793053967629193954,30551213305446665098012,6302376030177265393071300175488450140713104729409336939467,257527470516024240295744460,30551086949543556977613,14006027804573481474493800821765010346412151764,1670529160174675801961319803546894155108148187983141514297124946448729339582253749967386809343]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 19802482095183779115284140112287107386739558331369191651495068422539181896831233332323751460591805993834750823402275417615220479674540284507661792164171682929739622281188921458074095089906236662801021009216070415644778506011036837268398480633474278392771096220919392124631322265856938455913056673921487476830929591962972862397838224019654802972488252973107950962321368600804696248031647871948704723408298902122944153533570509410463493915786284665754249081401058028659847054617295521786345942715325563802068057002948116620764945838160595807634769686864309956131514323234662509345286656361511305870359887490271561897962671649249500112305227052181958852560332910071301535586362960620551847229721584702609649459237481739146160982536726375354186422717941069791747919412898338071238468224911900543457650896695603103659299047804359114261496861866172969131373820691996091039859496160169123035724674833916932011115719561668204295822704106468964649927620932857001839995512705690992213155669784458117350504926491564524796991715023737375715819101453077588278094744410895279314820924899320038092783212656772646178844883324399540679817082910087053591801959750112108526588502475402491176585177848480970401271892319704176102278768767398259853256601018613713060812626230482325185851433754555369043200126088893333348616648703893982067572513221591049898168377147988860773046310932901441969554948986708042326644655263324634349989234941539091540064459530336658231036493567393642885557918267510151999568973046504008648873185720098255004261826865311257058421362738735603483992046962668104839621314444995614128246709332212795637104795281276063290985490399070072724012473223571118182271143236525631949791999037412719289494534452028022409242950513344389376318795828036541497180946232767663254221652218307287016126093171513777625432882753705435529987225850687789740747167026926255304522875576941570610051452997564304739871111297193926474732809463061898344851405456243660560212448437084711775855941783174940077309654504401348673319865079837288828554926225573346660750581814958070984505037970542133668010758007123291430304814078182935478228637122651648377332874031323079986127896693680676665924570527672358238014472035879428735413275620139492938482251241414654438034959830658301951578282474865599606139013003551357121625590551343522167409173683526099544638547357986665602138821844698478141100085915915974864908081063245485928287660100189581229335400268467548915346566315749579238023262063632427037480493062792386738574315940268323189178157228635043721517629172514102256842217537204146073798986785987556732750398131915521676121366100766449290069787306184913030653259820092510050394243114448863910026932451605513972595980152795968816400067744782708555833233810740626354881624017658525998845625535520999147096191034838479166833380768639186753135444831320828945794927572307857892389185941123905644530908608522192685309)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2079965361398698948907810526285,114094019924,113020540245,110873253206,25962752060549764298607203038303575,3793203032468739777818263033176,20528274693986792055417305246897497,302259497341767517918795098,302259202175810550217938268,461828554846790343225611613,37339633152170875229535,3070233959825105641224507954528,696967412583903376551116235834102146798946,24015403004543193405155310282773859,25151356598887265412911167240443236,555397985947308205534136540027246759581030,11463938854585229570561730549719807801070753131,4159633293247878345022501786988,3080149569840360739476367480173,25962752021863695313052503131985262,388084079850297972158829935,3070273863969513885511768937840,3464762926782885070144123875202082465522368483809203657807488877892979,34831632655246777521525,25475944477188039748974511996179830,111949288823,3070233959382329738058779628920,3624823851101936661010415195513,696981374102783355927101626065837685216635,374784271350003903954097533,3793201823100090208032274453887,30830530401702795198825277953578368,489630011036498777707058562,3466348180898822679940456748420,3783299521305122770042350179717,9317956058027188911068416241286539404453251273538647954829,32470161148251430589839,25962752021863695096846731642181008,379620269776376397172643217,3783299521304906568672933287316,26043881735241000870702729293338013,85080896283817780883480220993607144862,138253991942917700901246200487795955105,51629064439224582960477903520625494375914833317783277138810301,37191734672094975071679,414712147810855180853241985112982291653673880855689374680998712776,5709671402691565407028321741493552573827749324,93912587276462530966211053703231929527828565235176,92816594787591357894925051541287876020064956159474,92815524330009192308050708189222396952450138347000,514878263531535410374481802548224207404557886672573951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 131808264403705763786457640344856233560103690804237282808082896449405227176322399275917047167232493723935059563900352195747023726121798942824452863850871536045818841670464818185181233084448830578808553956058666194990458276765344470148276744097717174788009422220413195805882850749781024850678911797004394598492794607545832065153859576532554528028576296500498097192280360587030047121474055745122268298154680590748481542207950483330580651724798518540845341873823921932950928763929019242017593266605034768968148462783199677622351407709946344260102148239003452368498761108133704839013095159190961372685568831266670030260120532794491218254645161419323895620965138589966493179544922300961077356263908505520354993708354987707531043376237016999077247915330100633768546138261623491453590141419732082635947251783733718479401539333113099643850984176492769865365563441553966964321611461596023044835216882150857884458448369037834717402291968736219593105165698713234475625724327572408862565245182348672310530892625999480981351906301758914787462374902763970072216115061847373152905742174395771539820809723349519670061810293759670720625760146000989214974577218759815801592495755637257236910764922252097389627971098891865415124504819032951984747279732687324483736748840051028622423094197404815403795018741847343164999396063706402964981568007679255740363645413378167981317725171182154899932486921291387294126149137995245364169513798296862970514946900161871944682737570612392284789370647120493614528131978057566869331264851470083235695854091115000306576171712728353900547565937886396017413791580219112374819776837420082741112164447070514543488506132681895071316424702425642690594035297898675984253111644969139155283023994834661031564215085525274869318458215997687234784765054251847671345374009515313239918068068471853464188184827303955419385001645879089921445149283287838841358409733567394222798832160393942318686755831381385458764705743922405617108811521996749368394828977222286033888578989944344030399105331063629825839036279755504435460466962332159950674729274286240041596955337229564878115845110619777087904651435961392130793268605999401954408762953046273739916842685324019705871304376759850643504572966399087243397886039966789411332467474005069079761431979763376891472615339516134775698626969957114481081214325619399592973183123116225022082640820580402553498675373620883197020186763522507924765525497352025781809778427303146456299870588655736649000831271979259451309628512477826847655044933636394431679039954494794671515524090744136804819593085231727512592805025499035323837411802716295747598032616599935140107490186008517960984559629885025898673403371457190702574100271180486981457853441108227305103962916226502462765476699496060976049884439938891536345050063963779433992802229661253423134784815856044722975196401729640481578324764007302142297124692994274713300793539375688090723724091444449330415671613657226394354076)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [116241962518,6302367047056782461874712898433028103004470552435197515466,23909826915584906827472,37487134778853996598994,35420667275173707650772,26861378024972473800406,23909718829193849738968,2476109802223759500190170060505,2505820363166608626787749041882,696981373615926245292694270235690526578395,37487062721259958671069,220050178208687569570338526,33059484033738884519648,23909772878986988361441,32321614270791040505571,37191986873674107360997,696970071039894946381681397786508253992682,37191554706249824999150,102822352624,3793203037191682791817545258737,270826244341085788651362034,307094019379952799304161014,3763492480676610709047746139895,37486702611429177890553,459410703171527897864083196,10385851581424081578169382155884291,85080896402675740690495679971961870085,680637185043761743939122031412482794526470,2416724952245188739340851320584,2416724951802412891149093476105,93912810332915173376816917974898688933814273873693,85080896402675740690495677771059336990,5709671416650001142840272022768066078206072607,25962752094399687247816819125557037,374785156793719442012575535,468280382616925646485327670351186534471530,6302367045231065173748113132660572111410316118464618862443,51629113479075678573262649035653278321935563689615534471812972,51629113479081525293522931286237793856398850559778325850789741,6302367043769385108677550486531693331291804978689435015022,51628990852494010498395472359719278798555260567209207454275439,51628990804603159872394966244826660525561821786863484540327792,51628990855490455122417403869975369986069860091380774192060273,6302367044866180435254933784168918843173108758992643200882,51628990804598043992167219275565209448621743416583084896982899,51628990852494010498395467041995989342210430167351640437593972,6302367047423986706545602136010499586172388887127085324149,51628990855490454453275261874679277995621461452876465879422840,30830530399284500837729461193283453,3763492480381408751883483223934,3464771154908224265211096509067414857406930805423155484712484606187519]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 62003843188481586014593696663031049931604430404182687064592668135160838509464143950503777225898142081025920079574471112421223151054912964761737562480509981641132830435654921699530565721718951223866382223247044197053690834567688587024326435704451747073433111321843917278570349416674825031478420305063163172098081503227329557256158738770494104137011412805424028668365114567080049299244009729481697154494187516008522911311129592322708149527236887700073663726356921044087864829552516967014566080298576765242250804048852248983869495880340448160846864883443324236949730676278322492738681344656191721361464704888439509700667092652893814443115960124669815706593999975436610699117208972820099560521401167773401683123090839020372286397291704380964183250690799248615437944770179420585611267690269099283675174410896559570773434689563446981517261721854839157599694201521441151214127317933331329471510814815261126324552409789980724116487683881652742572479892558007014238470450579826409410513250431613629128988680865488862291426752217296277443982509688236068151815826324231080643019525721200226420885790450011022805495598176429711495170625896969632497893341543962567449815177065716511089613934809146933355846569463631902039850147478855385620470115980753337095569025139274763114537044378548238032582885070572555867258947133821844922114489963204763700755546099119412092506499082965789127757343419910570418090002477693665649842380865218207494258460203262063387339909657503677589012733187194827736102879776039430124732537358033081415742518525279471654518570209189746682702340218343736966414041407304919125007636806101326317691104653592263160933774654530338960624590151754222820033241604427686187164285447338195159758686966418572669413636466546515123948361060218138263514957422678673229815695906999764332448969656735134245578747837229781304381021270732800054975986558691126021485110682364770217447220208796620567804593076718231527663537373700494141880685233731948899033260866932865674854485188024931052471893199033834241473187650532602375230995974217688449447682045140655924760413025814476778111817314755478977990701254971979394751253107638236123992109740215610013581324830314969069737202717190947875490314887548084522301531590458217600182901877848658383480102306134945571278637115564098765942747633974724648941457838117087457743166210767700023668144157314128698551617158687547036328407072300196385912257071181445515676183085011578391213210348769448317007684690069413413447953047385347082668265241487953420086333906922682877769759945025833411772301483547933140128171861088927232635441939440704624289639924991796669046389650563541178411513922981195330905625073584222912142563204991162094973230371141175243407521893988235336645897479459752898468662024630313810187163344435328056736576972740709536227325591593217540601005421629373724844205860355081634103340215045972180220241167655482808760293318204972202740153341036860353221694901492492765350773740026334612461149779058780213391661550448832511123525805168298916967169697980614398371823824)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51629113479081157821582205728700978419287961567941062057826305,32174472690159508330498,34535655966782998517763,34535439789602838222852,27451890065298370402309,34535655962384952006662,31584104822205959608327,29517817271173190391816,24795162540335207421961,406215605132538870822869002,360275537912893099765471243,340930363831955191593768972,340930363327552033328273421,442483380261475680100227086,336094069753274360757032975,336094070185633119124133904,324003335781555780356020241,423138205676134613663029266,308303831273901293110204435,253902021276796855387789332,422944693088174815207534823756544576337184847242143711096617605152,3763491271455481050856539723809,2773092083064675681564833224738,3109856503562975099229216086051,8600633083084024328786146398640164,493256788495342665231177765,4278446517043463291804777191462,493257378863210619048630311,4278463442890525758129441544232,115168221225,4248692427096181505826641582123,105504938028,475112864947218479671547950,475123491568991181428037680,106578024497,106579531826,106580187187,107651504180,107654649909,484794307758040261008234551,484794898125908214825687097,109799381050,109799249979,109798922300,109798987837,6302367045231065173748113132660572111853290177812780849214,6302367045231065173748113132660572111410478248051204200511,6302367045231065173748113132660572111410226046472071452736,6302367045231065173748113132660579365703355770767181912129,6302367045231065173748113132660572111409847640742835886146,6302367045231065173748113132660572111410370161660147308611,6302367045231065173748113132660589037109912687800579561540,6302367045231065173748113132660572111410262075269090416709,6302367045231065173748113132660572111409847640746326530118,51628990834532885903344542782755575102565347587588946639755336,51628990834536540281924076459578530350268389036022563807205449,51628990834532886260221806819915543439757979056657901531994186,51629113479079332104294079128935205963296367575740037526231115,51628990834532885903344542782755406736674195086177695731030092,51628990834532885903344545441292765635453900058194253777770573,6302367047424031329822046859477870495841693018311422679118,51629064439222024395850611661830337153402491740059330631997519,51628990834532885903344542782755555295524719021504547716896848,6302367045231065173748113132660572111409847640742836312145,30255578934535570724946,34682797512225863112787,4863988760683452502,4863953572553267289,769331912827599145859797639213776796232280040981960796,32470161148247404025950,37339633152164432025696,2505892906980683546669371758689,295012731564541987458783330,37487134778853997385828,37487135036140255418471,51628990708807206526021325495974405518169269272411735487453291,295012731618624756815861871,2416697142818690463010056738928,2505892906980809614469024880753,51628990768673967389828038305049236869289346966438739872880755,302264220284781501363099764,2476148492572930182314990344309,2436534410725430145565474789494,3819512132756707448,25962752096817538851023880478267513,2416735833167861145145346496634,2525695107773648276458404780155,2416739461273719756116578146428,4576066273292425342,2476144861072528324441068771456,51628990855491916624076512844376513739818525460985959891114114,51628990834527770112368777268453083178912261281769013982304387,220051213280179667255105668,30831778316589461103425851427264647,28383337876451906590248092219828701221254031851074445938823836616735856776,3464762926381150553092334046043934951535802547811049493369186191448204,51628990855491916624076512844376513732564232583463243913402510,27156778182317086840980,35569592490168375711894,3464762924774040815446835199700017788781658107329844104339329446615192,63810651965122397204138449283530168476,2476164203885642158507327035549,2179039251643550627919248627870,3464762924371570628692394069852312238859923526586790025465805474666658,2129510768264001333967905724579,51628990708807206526010436460232935487338441284973918367815844,2476109802223759500195002423461,2337456890013122228009368131752,264782796933714012697237674,166172485977601756558102564550025910445,308303831273901288814614702,34978161647371867461807,295012731564508993519982768,2179001772729533281170834888881,411048357058066173695498419,270826835087190140470204597,290175256011325970941253815,696981374102783355927101626065837685741752,166172485670591416561234960056685762747,2069153403604909313644324564816465576990911,28883389355890008650011861386041537,1743228743095269751715900168387,422944692916502385902450671946205503968743320525152708270493046981,3763492480381300674281539541194,2387020430027524740010880669899,2337458098201018016701543389388,3109858921414632362678089488589,19148892559436573398894741836929230,295010370147122172668811471,422945295886127782881038184745297209060363362271828018460607420625,37045314008291889780947,295012731672674566862411988,2416724951802412882353000192213,2297893588806168727225953851606,303472260534549017392715992,307094757591989314265684186,3464762921157694540174413518719384070108734443684762471520816470464731,422944691886563602003620586675739527745565230351692071034005264606,2387033729982698209565729757407,36455018197933184129249,6302367045230440687541693605065983685888303737318464067810,27451889966313866500324,34831632655242214119654,25962752096817538851017280992876776,2179001774795568621825156585708,34978918342278345529585,3109856503562993133419739551988,3783299521305176813237878626549,308303683537812519241292022,28042438110221288937720,3080149569840360730678126450938,227305653569578170133059835,227305653569584767202826492,25680714168521618856190,6302367046327682094363908185312684681096674510470089316607,290167581445112009000786176,168822178809387606603971444087015479554,1862070986719092325309359888644,2476152119645536931389383809285,67797605706495997293460516603259197703,3783299521305176784648696469768,2357323175976059072650696005900,2436561009897618968197820127502,290175846667452899757824273,3109856503120091105275994413330,307098446706524521676904724,307090477604956506113710358,25962752021863400093087530717976855,305895130084535885419649306,220049882736481432115583259,2228556853214911784722152954140,3892234614885201898028365322526,167500902667128020416826783050263828769,102820190498,25962752060549764298589608973474083,168167626213903181131345639724951935270,2080011867345974132072969990744461946951976,3773395991840137655824617052457,696981372966780223431342817348940668377388,37634727000958949562670,94767126831,304676020545159103629891889,23204334450932379557535878146890035,74445774203715787254945616538280204596,3783433726238289540885537298742,23909772878988867475767,27599482034482358163768,5709671416650001251754816520731342320740636986,696982703330798934589699265315005591984443,32617663014660034664764,276870726549892051369924926,374785156793719442013100352,51629138004999776671676975681865592769225607263612768728586561,3070240004454149668973682399554,257528946742000473762339140,3763492480676610709049088317765,6302373037021778334914255661959854765229861697397225462087,3464762918345258711606539794597002723321816907412459898013818973100360,3464762915934753562508456689478944571727993448790200044034791618943305,3464762915934753562508456689478944571322345256717166635555846593222986,26861305925593503570251,1383073708244919693518825412260563230988622,3723877189608053051911195859280,85080895838114635599865756829499791698,25962752096817538851015077942565204,295010812923025336249751893,2337456890013122232409830594903,577178715886279451109385750502753301633369,270826097397773511752161627,1842265156787323367406785075550,3109856504005751019983640271199,696941491907749485809496385997084092307818,3464762925778377015280453109306147591401830530321748581339659314174315,37931100034759789123948,22716853402798152146275088674101615,1303830852043643750387947343981274132915692465446908279940945271275385091011174856455468915058,395290008055179376876779650784708210715686244133574034826505050168886992081532820490794110455280912599994837794855423]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1785210897255777578522913766443589336120189923946517107738316852325575810968395395533432263237513220446013821089579829402680776876476186670977899613271796193869749277414677079161484589088091047588933326986456354134778006286981648727071132076851616252447257449452667337585730161110525491551066927581704245689917643126726641204231594790039153148488777183166024917495889577558664351775058045293540527076896633731993554654552619853611453714183006285822224949589663575158375072169469446984869089171755852019140694604871903555046291541597822409873896787379804573263596405384555545483312563231225341321903415085888067411304573811664337725681213019009304140580299296921135923825192633197230340045905350881031144791653646924728180212862736515634197121670539251681518395509073554646431360831180005855381801665226622140882033473933578643026303701702123790366470914357070749322750198508418715026888312182139799431376700437011809920297121973492779859690299418129558952862975423353745841505998360753672390808740515164637556362581630783335970163402900532158697108019846984227433612265926641846755393169106604068237767309897516997190961450134728832938097216689106203132646316081610750824837361184485095378971148945693481422266446609464988366563080163338086779658973909482848233269946992208972215118022103290110644652744524031690392442676786957453572049640711851884867695534324909044899293162927988941921929481365512380563876440477799506119800998400823202409089689809216383390790971292028120022662374594475584815164772661128290816547657146310936336847087770474787115970152469468420169072518998280479432692046781820605211088059233519309610545567215397591141985002264344890903356081097835440040346586809243581635655561755996715029407390870516359515129130344465189880710093284267113924445074542523742408027311181294615433920345394623588170940184062478607475701250451085923672330896265023528178010924393443018578919434729336747288517251247387041802615297638185411658397076219664342387335800733060110321120790161926765597776225664142116069193316694799144018145454382454448749068442207386462774262719919707874446737950704980421980495178384576567431540498984830997449915213592588073782941416822074477949624405430257749614258821218104450065737701605131961315926717876749312118382313615761411249873872671833669762830385988358270359752300351056038474950733342118789758819558351247091939132121842013969379826348904971014201955982307702342353232040725334341269176785721542792948207058627249829712671902408221386858425202511406574270283377297627031388787861397874647665438048340500449245325929227239723643085301768800176444475095178329447246445092926758705978055867850842202012702817406665890068146120964754364164903414834308852205682420792283188441804784078535023114794323020364140306812670159664888554822642023361490634466128028631936233928318256275902402685623893240094521338330825455930635372625960818040650775559400223506068220638689388803032105467490423012437088624183914853815096068193528790164035892681189736273480517537031206524586147131809823297091635063524522929092152396550428898025685114746600381863265955510007258697053058319153539143531936811600143354508133161820974925810762295277381159149757276589838766625106572043568598208268004555354646611404440642452054068599022788881475342693751069860753702319578902468678934487050808971884703081001903699472001950467215557423508552361614396320836941806396788206821932708583064339428461698827026083208641473733129434038955313958814091576435920003190019175213081080027874950891421587937650067813098686676461383406542729531119572583668298725360101130338007885741927031621629442238325464978546491352146002695454508188544356036345622532984729887947381877)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [291376655703572692219435564,3070233959825051595825124317879,305895129976429699126926008,769331912827599145859554240392594810120806028348267198,51628990708807206525955987958293336594065701233172116015454912,3763492480381156539303864474305,305885979526585640750291650,5709671412660369727223117164495756429138107080,2387032521352044518912463149769,2416735833167915194939288623819,2476167837747515529981718928076,28383337896203184562446043939303038094950498367642649848506016542718466765,24015403015424706445376282373135054,3070244839271966386558696987343,2436557382677474330519436204752,28558890586300848794977315641629393,9087618902005669670419954672147155,302264220284781517201021652,2466271569364566459110237280984,307102579966246302905309914,25680714304861597833948,2387033729982914386746694343392,285334093019179959473773281,305893063778893483495561955,85080490189924980418096507144166087396,13827159004460654736820486876101890863656540902,16950254236503935526301952709224730419492756199,213351479155266679680882796648219745005,25962752094399687139728229582412526,3070166259093691409269766527727,295005647204103770776640240,422944692524096712780596620197364663039658895556333395892659067634,74445774203715786664649797383481400052,284125314881608709078588149,28383337850123833673126756670613332925401965096344783797948587007060253430,24014927624686742370886763183381240,28383337853412432282620070671818153232364423245741897973973161777307097850,2337449635720280714297320446715,357850307612056555664677629,67797524626382444011397843746247809791,422945697620638847628607070235820294351013992822612492955835210497,264782501767774641478081283,3070196483124643542324197759759,24015373314535170207209913720806161,305889374159862760184126336,20609404264692992936751776686381954,3464771155711938543500735699657764179321221690753444697837358896421817,3464771154907537707211346263412808727827696027228160934443285786958798,3464771154907537707210250137184810550639043263603623722178543837551585,70273907746768346898903122848232723486359261861344094277162390754126699601140992773134714584834546687]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 778236005708295268420230700155129374796411409042981370890818267659116778828442034483383792154148872171800501136464821425390567802348625399284533378836170032088343110155613137698695407460808517751831081743702504862566761978690201568665864186266998109858330360518898882379962528889868866650481552686187512348964039798978611539649226643125958882013904249590268950648268190961131787432971347757792487243208803880511597374813492347040069432523636759565566394709079023104702299088783900090136671945011137258451613987804726731342605287672927608255098859755154772422346714523643738860140168884558686101258327025319538232747912032377156504532209709359313215391612901958488325807915128404294814921940763685276395693869307821731764752100681367374329345922027569387329974349883170102540594931966766432392097059074295397132255915655856118018882020888506245251836460227189871433333592840817069152660806912667654615925633733601017130532820101695771916157519775114607020250201546293109429923862144727250215294640482150223310602954628868379080938975707150208794645421988711024320746383966183727063358757662770810788077554829944859766219773244366822430466313039621799039319953192541182553757651119325223281801170099221459960085989271169410422093049154919764950871480054751831152421464104964743344824097229225224804546909644925178483606226172151043516614088743999116751346957444386699535031065136855420106455653810518315032448740897868768098464729384253469977325688082495398616342935351504217487582310636969464092814139016836637793334267769686216485057430091661238392762952192984953387688263565105602314552332297001717881937169132179439344923003906102386904503196833900263196839924579230576083987050044449018263169841197940735556975394685514463314830917998739811319581038186369632111292976409580290908787367309243958949990002933287249136920352280980671970493380817448633817286366747639288956293020069418755059711888329334129697341909395067731811708355209363024606597378210048350917329194745372736416799201184806904370201878822028331114255793617523362668145506114045074796135691480711495790551286770750270769991826751360297985758921540321000526028699994031259388240025880207703345611824302953746607575329645761297931549162043882889885397510962315437241334280879336131377154697627239308963184826908101329152098537383273695535871555638785414759910684583566161909997323096931636776011346221857330120512143488640615479329378718542097817688462953129936459131391813869944347645275935408796682156079663918545782295018799397363726383813406408261165826129442805403039969636381891081414661874134827388988066140662840026024286197102310543502716729416368558134567719217361028508850028953450963686752253376974806448896968366195511201476996717898326347506081478276916333305541865369875139102951491299096191376999356928498141873969708275682675310861411356521769094201940298381928697054606987255904615287074887035970905726847312802783574778056412323651817089363432795162816488499331792)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [24014927634359182107612508970032291,478752777568851908727479466,307100807313395375960136875,206050948117094091949500404585345522866,51628990855488992817833459780577285943972864352942825569295545,6302382016488150306411241382766657236929579262215617551563,27894846130026611875022,6302367045231377476737696363879832599203622986302616804560,3109856503120181183866148920529,6302367029883692202882133356962028258174104787358777122005,51628990708807206526010436460232935490967284779154061361716438,33797822254624552361176,295005647150023189973277914,22717170368644487329768272528841948,37634727000954654072033,193451598171228710346661091,25962752021863400093087526690987236,25962752021863400093087526422355173,304676020346983128644852967,307093871986212386994330857,37191897052389272591595,247857539806734889492552941,162181069700055300785376177381485386992,2386996253282290156061313080562,19148456740462739556785849406528759,5709682301696517132684382637595283649372757245,304682365846738904432778495,3464762919148727715774910292742785055430897973637993327669349220392192,26861720371111921392897,51628990855491916133318554365842506426821180869107825536965890,37340443892473248226563,31436639006588096060678,37340461887071689809159,37340011494119845043464,51628990708807206525955987958049888251655366391758407968529673,27156868263103848160522,422944693210801400164077621470006887957146120360148850421571820811,442483380261466868974722316,459410703171512495842434317,276876482798848542256012558,302264220284781502705278223,264782501767774642820324624,272041074776381591135362321,459410555597559907776634130,301055737187024657055358227,243019918301084286475345177,411053227052551430178741532,3525804362961725590651708677405,422944691886563602003620673797330704533223066076070379158167133470,1109328479248702872074074791199,422944692965566191376033021079287355584277012337189821547424292128,1267792054142494204109090364707,20284578701906152033814639065144612,7789386226204146541703005213367589,20608176124192823071773857920720166,9087618921352024811390322480586023,3464762921559134800124520345680923584528504455675708390629582918950184,252582202588480234453816423091140697385,253907698650631607918955630976775789866,83085512698250258351621328679371316523,57163132643667681455728475384666266924,70456386216586847059251190246918004013,85080733846238899944036504130804292918,696981374102783355927101626057038639701303,555392668548685893131951695983097139043640,1137445807864647083870656279453923267145172274601893177,37339633152170874707260,305886274782583806887894351,226095842306254599969643886,51629088959151774866992961190435423651576007988739624024710512,769331912827599145860122147857866589670583401601867158,93912587015087786359670211902262319090994278342042,696982703574187846202461666431055875579293,310730685608728473560161694,307104351141907755173977504,3109858921414614328486222699937,3464762924371962947553048034511982576779088986982980391703099137629604,461847149182795861154799015,696981374102704099959293510582974077509046,696982698705854903083654755735878830333367,3070244840157428127491186433464,150907894869622587603185731867889738111368883314107,3109858921414632362679431142844,29517817299764519411133,6302379024065242793363465358247157476777974215010623462847,212796772756690750714387904,10385851542738602978499239236574683,374784418923954293264588253,430393531643407235837730271,305894244640800547561446881,19797890041790804217986280237178340,17850550900179861893186884204633576,2505892903733876423708277284329,2545474339565615470362938056170,3464762924774040815446835199700017788781687828771119329997589597953516,422944692916493396935515176522035535829093162805047337030578904558,3070233967941727076852239113711,374785747035486605189783025,461828554846755158048349683,422945496753347391179201624569420974431710152049806043548552044021,2198807604727427660518250978807,2525695107773648283055474548216,290165958942384804478852602,2505855422014891020492617424379,3464762925577264596381231898737000734598318168763008953214669161799167]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 211746257423419035898332586619843636092928820146923621174623126574884901784491254929702173377398254566406487146953664678814440505788037667711502073721750767423699972261256910029921158019036511185681161376878960583000972153419529537079789232691153217198073341587009010844027975407148984158406926173381331396288962431077029420549114691811569203858083321012985944297770567989074914590882923696763195811916558227234708927375862654794168502239875094371965401435935560454646877730027683711581552167771508992317557666600563096516036909716137749407129765894885984255195197297404458603087779992201950140483568540411873787861868614649002695716880709676968262155603604314363578179391011902040563684647792715242491987772475951607378335705307154471639725459544695293184994221677356455219387950250866447907154254668746584843709767787895725673478648797099306124339245748899205627909297715888120902889662253378165338208007618249646523838516425176540679535521984650713931190078616436422624895193338209932095982857535376595139144888034431504589990234928494742453757025748289340943719957996867168716451898138776052680949117145177338077758864631413445278589640892740735003336135711221802679164153422858694585641122036077560837949321212953290807472993408620099451247971166157892519946412524606729982064449248508734876348081239243241745558207798043013797195524443478377668519184326027937848204894360512314360666207186522582723620296916445963101871944115787432190943996251831799185213223129930116779290568441527240173944529383553262604029565375015210086295655972174383695424067935202164956320523127874448180587739886263348590962771787981521788837936592819883831878600217439560363684434424851147165105011964628247255214778364525020366366038460519618046865025667461221912373338441248072625812864804672642516757588625507948522114427518662601101914745773185098072357518672994815059027807200866776390906355156875863936286154130104560092175962285858886386237694545366204599807217993095711511323956959976891741481669721648079418517032111809945178392607783175239909335083265345862588672651292427474891285237737573916667496896287891528277626002269276977397553773723838537819298287196502810471829927130798086448950246790755260816061544285189444654462702559725485805473016967446262586194232707338658599540905208367764132154500920798021709276323778641971152352807978777818363882918232947538607651007975964231697001328559473165511945056645500307895484027348160197486375834520713918210431750329555744315906173990181600505463783673697849067751348378304573951089620203199166092837584485761317619053005007479426443290987967120595754869016737099329590650028986971755928045449180720909557368685800697023940855007638997165527747386368884509856487583811742242451445035562588416046251123767784812724393392768258165576813993641036697163663122158299476050529323351256679403654028659005547058997679200925152742176090443266722789367435557959290976898371395722197127780432190499160673720424432647794518779875447428351634828498744963184303761405733005444785934459732943930940017975112492618784592862338674013471537078153875713520680729200945959303859106412817691688860308076843804639829573075877544643998297045739135980116063044854829013334084718145374255435318042621)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [285340734711847580704873987,3109892780634776616443053678084,308308849382854663074553349,379621450331966117467987462,305892916078840100493893128,422944692965572178782865756455817506530115442769650596989069729289,302259054493771569484635659,37272306354354142867972021413906551431710042627597,25962752096817538851017276697386510,2387033729982698209564119113231,2387033728949644492846276320784,422944692916451492760569652096820471301702408441041772567913078292,2387033729982662174168150744600,232516414514096059947821884547419680562440315061182559740547010706353276886557,25680461966938727554591,22433835080338885352993,3179155757435102593695609921112,51628990708809033447707597128710230267868816234311884190555783,769333742246985207964825687470403897270381250245598910,37486918810581583503041,23319422911065019686598,290167876593017188353613511,3464762919148727715774910292742787049272891651011802683379939640909512,307094019776269566512963274,769333376871575878562247483450210787355086667593850580,2941500285440398139889424539349,696967412583903371714232239643079863738072,150905753736710110525935949619459159074076887293671,116070898748993955215154921,2832519253416520878227651763947,3464762924372085547196317305620658555376367469588019388435118880497388,227305653569578170133159661,25962752060549764262578407898849006,494463942418609938515959535,3793203037191682791815397777136,3080149578991026745310465466097,10304424798714567805537474441617138,28383337807336295833341671552430989181580893452738947746547536283149803252,22717170354137377494408116401020661,51628990708807206526015880978103670502755183840686260685676325,2030447760270347919835995938685,3842681952546502449131768651646,94229995391,3763492480380958365525756190615,305895130102515090966093721,302264220266753909519622042,51629088959148850213310705534901989931411948125155431762141093,305885831952626452662230985,257528946850100063522168779,295005499630151179220688862,11463938844615208295858180163580061410232999904,212796772756637965832396769,85075865770817532749033080858889461731,51628990708807206525955987958049917968261971392655076174897124,232516414514096059948042587860047133668837558420779213290437653317401938534373,2337458098053444077306006511591,291384329783294536016404458,2179001772729515266772325408747,2337458099824367543776212197356,51629064439222024708153601245061556396964585450357832669241326,2693850619857224027070871642096,25962752060549764298607201159258097,2505855422015125207673240854514,168167626213910435128985185269029412851,23285474029140240649479316111663095,46773717312050032368486496399403298271832291614712,51628990708807206526015882971945693897944228832974172115476474,2416697142818690463012472659963,220051213172135061398167549,24015403058946036005546128728760318,3070244840157428127488770416639]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4888616793958021077931735694570439189407696493410114626027930480858976118110294294893390518537617333307870898153744838521272387372932137309452007352012364062446293886712477645113239166335432809956213947757533436022963109069003477845428979400732270866105416644066386689320852172922602670133860768731624686771672552822586361590444596750359942542784972840795174575108324586642138633705870855849011738700884462298582327876769655113312183372615564359010016972826209326141539530754199408373127042625184919538717647040463199362062835971640846044119216736712117190666215151906447933324612221929744603179519218695756760752830892415424011350766618766386641464656188084306906378347172243108695950939430550534875571859616056802594179401103978054762834979414499695783623799644357042944935028180206443146423788843830692289253283865248711179428186369365105553631827857732939204441587835107446548059574770131704032336858694461568833487292692539160625097551103485248295008107552748162592146947269390456112563626277438055570689613536126376408613922996095394877485227383377261975560414060994037093491081968635996429682578812391210640878089842953851679616075941508113509698770987908689227877784219070849345077323301613231076855646189697748138339827505326803686313492030998370011020676276201443988864056093611352243848707988367207491136777727456211745191940221366860475011604649310932387815367194410741561003467137011753074023671360504694749248316613232020563960935771746313091004597310447485057648167581709226075919833444632787944580075605468181992673301232307517127182150080146762639079513386590284849913213031459995469957469442392275361806354042133681392197979462628528633293979853973916473346493151339848897971865055419161309462538138273254919276010746582421356763087105090469968017745234305557408642117760521189851056096858644956621179802279324381864915057638131629141365430780698419541761750963119823540415820385058677106875251204993490133797760239620778471635966595262044386496712237480650683419889784570458692059515288330438011473534100593902927598171220044357444233224734355980322280981733183308018306763441120763545637059284186206069109933096674370714467557613039025214334790777322153079349162947771761473277080746137688431035840045460680880027631095736805633852116659779682800443070646955718843507321124395863066263956509532537781751810612563480199503259999043314078956084746824009143908817878282028820534615300806344228233446771181132520663109569317356223286835953479718974064792734961757924998616651346580198581345793693189566619531888901541579872741969236798596751720868746406941621574438510842612612504014663139266345130475782964690583858293906921992065035495183091321041377682729428811869006482820579984588225999949290082281629252027973218368143581548747146208564561728817816312615657180324756882738106420366576933031725324867270532225643225115568392446136976321389990813233219435013613009488033426624725266489253415499294104286504788519139665185512100856949700830277632433405226963448248497127239880357317355040437135759090976053931942128621042681918224367685615568119729474810587100977102996722981445325794889052197023564868519813014974473039617810454711420985304348098281633774)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [307093872184388361979371521,3109815400085126236027799543819,3109815400085126236027799642124,374793864827864733374980110,45749042318667342389264,24015403058946036005546125238116370,3783299521305122741461758976021,295010370147117773816504349,307088411101245885639860254,28383337840248395676912882343654511309413930479116241600873977709645144097,1109328481019049873395005071397,284124281611710407660216361,28383337807336295833341671551717229196358115896585347725756535308814524460,78947133791252780978201759949594864342539654143378379686158381,80554071835511771253743722041936026945061857137161172521459758,81960142624238387744842938872734544271841975277358900164468783,79549735557849902331529995734222800368058670786684710911516720,80554071835511771253743722041936026994635047657798956433580081,78143664769123285840430778903424283090851743167124767180628018,78947133791252780978201759949594864392112844664016163598278707,82161009879770761529285684134277189547584060130943965356761140,646734920017942781773428817507082183844928280286939862358217891893,28383337807336295833341671551717250977088054867830922384671193859312721974,422944691886548635860408418651182624851363595711765633884077989944,51628990708807206525928762042380691490829569692624955525799993,28383337807336295833341671551717250985064396497252317246532789005780721722,79549735557849902331529995734222909314033911894352613080342587,28383337807336295833341671551717229195693907606314550731049664449253351484,28383337807336295833341671551717229191040717066278465135963778037837865021,232516303317698935466734973356417868038034953744848258660471808363108581449790,373638796267585373092199097988647008671989374916448244509302700122245257437247,1862070986719092312114951921729,2773165830933891100104580145218,220050178208667777019191363,3464762915934606424968465765590471445160426916444187971873444339163205,35049033883337267749274819225722953,290163449374439498061226104,295009779797226828402893016,232516303317698935466734973357148618867581465252847638173627884122781580992734,56377825827973983314143,290168910709783553533026529,3464762924371276359616628063740735504303240588002832015844846275666146,295005647258153567938289892,212686864880023668691468349528762786022,28383337807336295833341671551717229196358115827231690272924691100755763432,769333376871815440671629813590778685338236283115577580,28558900526089675608296524681814254,85080896283817785163665322033730822385,411052931922660649335398651,3070215825937757376390993780994,274490611761449387114373338842778411272,26861305789239030292745,31436566948994058133773,374784271350003903954624783,696981374102545643634264981916586035650832,20447085561906633660997556066197780,19797474050411551790983690829242647,308312833789489383155114317,3179184781838457049551477842254,232516303317698935466734973356417868021695418200934744336643009196279651180884,127827189572650652902866074428154420686124409343421764782486171668505547124390558146175357,218841106508680543764783486,51629137999010179013733295503297371017055374303107475108569531,270820635972375050818724284,33059303885337755951550,257527913670236370182447551,162180501713348564617873144020632084931,696967412583883564673603673563082477543884,475120244689819433395429837,3464762915934729027613660425943259946672719818096173109704324220756430,3464762924372085547196317305620658555295237831173412706739329875354063,422944691886563602003620657463777092347987487239988049929636717009,51628990840509696135530978070042597569118026616928355361268178,232516303317698935466734973351667541533000901097532897293246518134127502500307,473913090099949039000691157,28383337807336295833341671551717250981077118197713395620138895373526573526,232516304018746416705569798643998941952225852179454055995843596654553767125463,304676167740719142908240349,1285031179692375118890286736160432554615263,304676167236186240122659296,28558900523671824005078462306886113,123632889677110334247870438826091389411,1904773556778589679343492901735775174967576896559277143008346135386842362854646244,10385851615274890025139938101010917,3464762925577558799603560111620604146727855106909284757011140307100146,159521558894413717665401239509644780020,3138931044100125487893367404670953082552917337849596256765,4316031297154180228295724629984786261211701615106592875007]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3270365491907398519870762694468118119870872244625336663937432530608948208954513088404234472130764951610044168316557604062892425392830544582303390011964973989686605345820637780219713271975680327470720984252340577364633323054115486610590592813571704365771445072702274107495838246890747759578055235385431824712513431160977591247746641024336213571424552817700880958997553205650009029096495821156663090311765196028463583578661446436730688540007847357356406675114340200636744171508752468074937379915548689463640614560218601376748677677216439006510458475784405611462252815739028839547740309473270335392475180853616741299643746532000675738339066683119086602595072339889677564025078709769783324632620640534469557992976560813550219981859923918727023809543110733124734413486914061066506523310239170817777762602614618477360519898053699744534887459752496457415520160306840695652824439451866812354851393102915031851947962855075077101197534122310309504747136887563256153827394399806079178147911506768526898855906596215471284866686168592835733917995505013051086356564135196401612444721346912933729035601201883350021744826304657018659162303940529212621219129504247532141953605417884335858927465722493099482180535014067965303637432060105840658790412377203905110303390853134428052966688233040637582105902239320248792522748853732959491328074444222139615338441278504767928227014896782541135211348362292146846754195931135692127805764350163682115673681970086319912694819201321971285537553271745762211367096706042049919001503242751791586016186662874125764377890566402802959351516924365575750753189576638911003544502517393520045997971749562493360529191771646730692905244306118647333348001573130280698162005945615115547188009003659096665907005337924611195165049570667872541931526914396872280552336802281669831617457136791804141211997295170532445082939956064461852346899286931670693163540594246909681209592479189191665921419817859683814939995068861928302143126373842540644136461698654035040475901820926542753326721312759956184892088388694065486161583755562972290803368702080030441197288927775766530797163944777171152683573701675562714844410723036980469046417242301942389707503602038440406715580062995410052851920669262488931632624808226016679667043969249445355965986719528639964680706542906117699313425655220132104916517330906800269380825109888117481933555566895912213636223475020950094018562749358633792217838981124317356908435825694114767198052065629598194924186289102638734819777669492123504521141735653999522269318338560626222405697083162468839751899029870230731539924413741327123264335059320177413840913039952202238433422626511424385881112234421445421641556681794182201243597196751266995332892914113611726393069154754076101075491342643360536081483112680491926671772454348672223917491916738726460699471314456620821399731667561226764056600050506686454896441573663716491491978002399592864213330438479432882206833013621753598293922192631275791784928180493918677076786046579285397209186898444801627743082884786692840972473752261828065122156926170443041858338602777175047379209437337603011861071110977958907882475396833638282966878984197740503251397448861930663712172263614030900344616546258160617004006363444200814980237018307912400275836369394662)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [232516303964754110725379340175872220963072744405070084606673005209537354179097,6302367047424120391230753942391220923478927487165149782592,259945322245334287285592641,30992789678531565876379096182628930,4107749086650344006,51628990708807206525972324835137790379431871890934994354610759,37487135018548069376585,210375525024782773476139594,307094609675629017053274700,24015472387221949565587707439227469,116986263029307291246060154489382937175,22716853391916786698027702912459364,256317953139404413196345957,257528356446190115055903339,422944692965455430376894363016398615638366004787920426811130159726,291385805829104797376520819,2387020429880185005392179798644,127827189572650652902866074428154469764900411445879182790227523824800897952052199497343605,2931607644130073821478550381174,473914123135642561435083383,422944692965455428549972682193936048583407411065944914446752457338,2416724952245188803117626335867,6302367045962128137505483350478422304960646203556085670524,2337507665930563710560560652926,2387033736033464457321937740415,56048266660562169551728800133733297306171452002611365695234688,16530282385046878003843,37635303532075701674630,51628990834535444289576772723763906651673958002243043083985543,2248670961509706490331322045985120718824077,31436512846421143691918,6302382016487302823647853654518682914448311693045094720151,3464762924773010885647518621846671013814194710719340895346816795845273,769333376871646660617637028112900851532950126082695837,769333376871842663260983488667855755306830824572494494,769333376871777329046534668482870787382203925075894943,769333376871809996153759078575363271344517374824194720,36749967916137334842017,6302367045231377476737696363879815673503774215387523359394,31436620998791220077219,34831578539479455081124,247857392611126455057883813,6302379023333599879554529403061808339153528530339039060646,285334092911086967051559591,305890554174958949322236584,2169098254481609867387779130025,422944692573136571915226815275331899635181535207440057437464601258,422944692278897426242054479094578172657615058400830524860723929771,1257898205234768078945442570924,10385802025136883935279261779665581,10385831768339709429784969992774318,3464762915934606424968465765590466127761665946293056266470470528934575,3464762915934606424968465765590482079633559060941368441519127331644080,28383337807336295833341671552297103029992116479606292033281617333261509297,85080734083956028926590880087207617203,84416120105873029470470410794578518708,85080895838114635157125884663571358389,3464762915934606424968465765672165136250761723478542188292064735666870,18421373885451976025779508284618478049950409400,855663428367075660407375518929193665245882729054545845672483436962176739788816415546081933424756993598137,6302367045962395947901673156339488305012248725330762965691,4090226434055945436083524838077,10385623761771669292130675460711103,3464762915934606424968465765590482078984393195771171112257935376687809,85075865770806650350441064556095120067,7850815194895731525790035860021832720237732549,297428516934256595875504842,295005499630151183516181196,6302367045962128137505483350478422304960646203556085670609,139587233524107021248928040063355519183711330738898,124241466326680709305561792502850144975639546569427,691536855420246817590898927419562785022697,1383055099052919267855436436452613795816172,422945697620623865408341668267306370551978014615109089686157828974,691536855420246821218119108112420023608183,1206053125179588413723822713612779824577137809949703963175522992376495767066715513098829636474,422945697620623865408341668267305964883972852487113685865285854103,1219692312215293996199478981108346393502620,51628990840509695867916585851999837029257580443717112073331622,1206053125179588413723822713612779824577137807026120820137229909154414976296665242683046601640,422945697620623865408341668267305964883972852339305442737940374493,127827189809801898028612803453873466167902469757530787284163605881673973608517953022338027,115117988364988289682648423631160209928515724865650082265875769365579419877335501432148733859022971903]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 423474501474860124629293046988259597401459134793613151320089244333856986461341442875393124361342323084242409584314644697059190884863816491352596949909751674818360988740489639641099418547415329433351687406799285926128618548869803433219918914448355577484225667893654486342221491764488955272929299069310488113093404968285927757529816053502770403359128197616548761860322036011380984873283798276703868748309751934903450408464335185695002047747796605332676642645868270925989317239681714699774371619137178127666005130307106855797437579118844382631015814198552108691772955414831488066688783366657354235690246823612216797155556042226174881483290908036592923884068028114651497782058743938541724876507095603066568779703594994499349634878670008991474065407365419496611476052554962258974497819867301186846131406535582830836499684360734262347462737153379529860940839295350695233286008050334514516208287708806640682476681808751790061318998917686924278026863135038160181762563022477376912163343672019527596107322499478161822863162979325127613562064652405188615705484020553636892437931175192850052743670018100876206651184087677874568249312543649675819466347296380323069242439649827871597990671838532788488734014884535971387666339551919067006002123464764178316430691834256604013617338495608205410810752077459636056757492391651112947921842506317316348972800532267694281153884207166699779393230377556389934259713647132527936787767592347604295899473905532252170939229937529108608987653488651697894418811314691808296110203866398605946445694516380075282281545049889099385100411988773857270059799216991610084923652877429215472254888991254186950540986611569261202748717223241464500667600188314580247914280798939938896910688044560452452735293169007529695969589285075527175029006357606905459305385829485417486520549393405542457487066891086528659000084079006394387629172606450942428322001465651096203171903024671076083799027682416784047108624658702050507750253189303057702951404325065196233214845039645540774652653514682899774592881763402906877917243797300439789768513569104814921865460957285378445875345223171431706583887818077505059322325037589587255624182987660503065920745180419618028058914027958347196958239653473722519392838812211321306150080104790836586510685917108416463743701047225098543069890673473542332027235440168496641331815997627878076162533339872675861296536905903023408643086693808259113752759984619726443140500112303736890155109391539755892112148125313522098223056162535118491444321164854449775664579243502056376316320726189718774264012535052485701605639470717862741801104417849378771022944708026207803161915882368589370307615078780977260155063381809755939784591879063609349779033408163755021424934524036135312215756870250181591251924667415129579997144181997955636980877932458242278256259772687130342064810416053619322639261134877384219652186608178726629028511579335434848524574778718058285447205534097432857106918700949397925903380452997324171412770874930273318588550846937156368689792530304209980160450108009516679122054280755806449780004439380143748682584845527916122688399087469894347390838800265220568414844148266735321888042653344794682591416171119632)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3763488853160777663870545044568,26861197702846362199257,2476177510334555939558418130168,290163449374439498061227273,51628990834527770112368777268453221835450511309952757085283597,1328613910220363751044945446242529485595921,3464762924371570628695317385424532404284141802755793282139141048673619,10385831787687245000189298854503867,769331912827599145859716519478882503509367277999138240,3109852884902137712962876286412,2248670961509864946656350574660313175958996,422945295886127766437539051222665285326009234607370160611036800473,1425324181617132255317369654087577871392202575654052935145386417952377682234166073492745545917615573126454477268363247168806126298619,11463225528358427511535256033069053281815242239]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 511149608465983424269607416968432725978770088249792765185892011034037911996225507703336726274124601531736518197519985421060913148306909609664368342062630069653490863148812217094746333011581408223299904067760761355778291932443127374031375133260077905804621812721192753880413673699037379443576032877237696239641454479814347109882904329618196748946109453447410569929310284762927087153031526287582972467123727449062446895948992886443594173468918371160728606724526754317889362080964843544770751243332089862078203340588238969499492538435182710791065165554333603157911987746749968079867880288417160564110225526178162024052329324173630585718642509747166121245576449534801999778687257850987238456875657483778033463636673997276132645035294952684075636314684086145936081076650776612980615600590572881613500344227562743087260530545417045441133110347278734114191219955368252367330203705007039627449241109370861403546579008046087725602159924060435798298139120843573085163458262973279358653414809299885224657779620412453827874743085829275322237129702928144320835926332151426072621222807980964517059349322579518501526415330992262409995480075035269200081284601024616359775840019402968848411643358469617806252190634248642564655257034301167378548548114843338834516512654968613330926780285789885428287571348454738152512620325848614371978474366501266329772970362360440075812931156673844493148515984167640702805243146082682145953525124871374837419508831615200721522684690975147748289093244026118536056688271094191264236062014410770992088417458054379243772331878541154386454768189202347082696236829375939376656438225006599765288337141152629544042986041696375210050236966284957857609680728289953234141821155352198321247390938652722972357037851243984127885274618097351220824094190000620571016342511699468441145004873845989909219282095980937070789678394721976872053655969978435889548200797553558860792895193826058973705848387128361915875018464363087456112395419193532779318941684893919762277333196090808020527222483354894490219187409317671556694826518107869742268022665731301031371318254605320214238589854854199070571166184284380105597824923068805551661402698102134299147747156269147474970353207276871910688615253626596686863747319502705301297352908603727639306783167378517115931178572120756700670641992941325718751470762956777102130026183064404199387748970928261513695874476913275268850461497736438694806091716994609518594410164132955253788744208230914156313194795052555861442367722152936685996630125373762221467729468008049309153310010400673523137646446893396070401283113353177182886369999545787999576423233752801382935232326881287249476936350401487314690659922085698985949464572462417933422346230260595945531126671829762972389810497040102427952311852592214866769287039516534165713943470861340245821929236648217318187991783123119563407860314685374786993531536457848814975381176716109)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [291384920349360462299768457,85080895838114635157125884663303546507,93912587015087786359828676694199524325570890737369,1709766039860482061696417324677295856559835,3464762915934606424968465765590482079633499639821401330770178742560477,220049883060769193393956575,295005647204103772118820578,70455412472758985807693058785398695651,295005499630151179220657894,15416493386689754300513593473181418,290169057184637907912402667,270826244305052601908143852,224882634860178119077439213,51628990819557608395140760952017793561892866919574540135999215,162181069680249471591476993420529706737,305894243776030252389770995,51628990708807206525955987958049888255281848342305785413904117,20852783340490156893750692578371318,1904773556778589679343894758927304233154927503308580990840879662654956082553988859,46773717306586240691852218624334817233959721379592,18421635229617928817938947511187146009670985481,25475964284228668315058909844973322,443689057994795513178302230,301058836564314606005331735,25476925075622780022012931720259353,15603904977130206653185185865132476278005166058080635249376500055564457228034191927086,14006555826428095419675884380261923514299492143,82962639637852618382446784930514276451956688065420186253797174,84416119897888222538150001747999336250,20528274684314352480884928457844540,232516303317698935466734973357514663375514666848824838866590462798859523630909,25475944480814817207829395441788735,3464762926379948932899664250609649193237006288026158360562637712172864,379619974628471217819821898,2476164204180808097878546818897,19797969280834093634738913020618578,2476177509301538271429877999444,270824769051853881242330966,28383337807336295833341671552297103033316484751289786709302944274157184856,4995971333752116876911113419877538653989447513,299516382524075620555564518149671009257949345279424979665777862502,310730685608772454025930599,15416493386690197022371360354740077,227305653569562776970372976,15603905006081652377029675168908046501675034352673772561616567415066777739007062484863,1383056426658025047081483312268045231925127,162183666115914681584691928581572011929,422944692401497069511325582317399728574388082395733482188079147004,86238097760005722134413421557363353636555231471615]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3519607207500510621038936779819804369666977994627188120393837850891732492478889642835062791525975713691838008447659775854891720366648379607372712035854481253262095528454886025274910717042851488128015925531231952241087223337619002699506349152788533213617324005666327587551342684721693458717045639493838993705321832832038954975769604533258872880933674540219860252908523868841687471166061113580551214838847460518789003387406467615382981415038488614456337418033100310974623832422851263832953459604489600749745647431953995168679501056820205670752539577187691048932567263759530189739201290213291200170285017250217789895359250334344548925943651591433627200129465141430270088228499814651213588783624908028363663069446148602798915224013916597881071591164824333605831792282028676090677422784902872373849061268088793116494666890439845437868993057739683906425825904620510788056324458320800045461656970296198671552880497759544910163470855616083728388140387616819678460533325942541500392995133194363983658954647777660096610765482062545310073452259514512100204721072748227468338507227019318353446150902418043989644377247740019317038635493192819353746639781493266558970044498871524594956940685322243444386549598230460158807895448180650972612020119135490121278546755193116145362600385883348092580444325749614254569347178082367261168724675317699914556708247112804784710123921350864808922322005456812614762877579418372394429952379835466127946919114159910897431813655719372366451880648325733061303778704134123823174946965529743740378819364575534396021459549525054485320943343880588357593940143321875788625195976817899258940980980309229664784747577231225479282703963943732363488027927425210833172606708738061446273395165670969491901425329480066626696846503848748759906852033437282066188092679776420696604069798739996317013887660352773679221921654098929053126831364085651992693483936473041680785481939174916953705362057749167038455724687229679779684434235635463878478387695632786329110554416897780482229341832374705928669453906407400616201471940609006340838633672747027486291086503919658015798256426420894341972429289162947221265230369199963860797686988331731222308584143397692022208088322566265487583054926053594536615266791081100678078273397086345604169620404773696151632048423420180902665945947639702526128253675733948630716498515365322651433177887147709541887879583806458839128790197172731824342732931111180932544918778841964837839188908239500929408950743282188882906970154609127447235723894440068398873441456735195685914907321512830525776599368836810328202593275095592308160723364633815179153582249922782920397513131993623352800693821631688577274930504232584116143783774178352294363460165765037328343725044329691695296510550743799969262297285905130267011276852217254996350810033964921664065931312845308238968686298057605851204559656226037003137283236812513855218382378455903541269346356218764480771358065211827101969187626313494439311817455402288188035063727024609476563103005925111704505335939976)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3109856503562993133414639053095,274495966981184685871136544758338824488,93912587015087786359818770755295011611864856832320,23204007592447390921342438517287234,1904773556778589679343492901735775175056807103931816670234926931204073028141885766,374791650047633387774748999,287759176754980183470483784,257528799168006098885650761,696982703330798934589404045295049274861899,3070159005391055660314035693900,22717259485820206041787909137967437,28383378341052065023757197903911066934343796512325341108092033532325669199,284086703297816961370299378606359153028301531000882750232651130345188550191446,257528799168047884085930327,769333376871777329046534668463527235677927609789098328,232516303978308141205064867530028439822017142199687367679252997709534489520480,37931064005956592707945,212686865177167964631703080961911335352,25962752094404409668349484321450425,301050128728224325094222266,3793161928547610526921206999505,93912587015087786359690024991209332063275347913171,769331912827610035560721004696396960275507286645123540,769331912827626369114333209742643202256664011519273462,20446174332844052682263137670638079]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 28226028682703853197490923459873309560719023503419035802246784553443330644123716888793796196871049831889182000909684273092339126458078368129802486132887975489525719030774561988981279897126682232104030386441580437739531381830899478168034886095352336224760128473055030430208285346385615265717029946938466975110556116186330651225365721525090968745757059640245835315878925133059456147758216196385243855423394133836594145211250947956912711252424079717111068276561446294129065785321637095729945861309984875650757474492875802534242733124901680250308054491953835221525190685283220125026654483413558417681003019959167062570903110863576501726685815011471440006056245761072351069600738853470282214625930147769033225008048344602417086089024063876859601725611812455660104376153433311256603720940260082419730340301534592018780443890993005015777769878177919045788251500365981570239894841399412406864983521934782222369523408764984874669298661897871605979709420860404940720082618493155058509371000128499421909712286564102610079591538725140512541663164924356757878056879934758530840809595981377385928159425110840752221529891945975217477698024130117434024382910654434151658714653711213022674066745907343826669743276667272620176505045888115782397417321228359549438065284608675075438160249174001157414975808006598978259869966982670914802818115062236189246720860892724154135983068211358849794649017995861720941070592111525119896044899978404526895697796479405418798200714914312342047730911754811180873457428880611639626939215925706990153537529218573353513224962550913351176162806342721989520178949783593037798022832619096493291368139175930598522446346295362302866888099475544015132963498242157160014927290775953368309817935485162588309802991251856731619337211560357205210872867860572302725427220862879641307707087674070850138094414579813427989241579897071096474595656430269963197297871970289803642435767009516596274028649147826361825868031618798421678617391539907907730898719653514122127714300180117329264310291224068388004718352684989230564118385534182595164374549174067798750060988980451721774255422539683053552218264733696921648720789730079426890737067852542097119489842292364566276852021009316776087541084835796008535602580319147087839035192114787462825822747656618634440168958980616387828950147395397837874542186012013053083751657639368902618248766911780221809358455248570847879392358698814553260117744435505888966588802172736524141408893528240171198368627683660845275863950062443342934266994819345941503855452163714907198896570208214566099964728648739220766409394611801979148655978857981144236006517825385240381639413779549157313834338531240793244101553145672845491724075823359406092636903175258241575167637743975850747441357944782684833139944676845972816435449056880792970525229073283396923550062162968734522805959432479567817437405398803067414874463734553947569676492216262634758675812082364)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6302385009642656104560284346737008616536684576027647977990,769331912827637261473226036564716394304720759818594823,28383337807337501184069277199988495587251848060206646864031847283042855437,1862087914927247936883016477199,23204334450932379989894637319301650,769331914477908736394953076527576470991967609341389331,769331912827637261473226036564716394304720759818594836,769331912827599145859067462558477588252253677493201429,422944692965455430742269772345800545013266104795648393226050906646,422944692965455430742269772349788715778451340054449989140922804759,422944691886566595158973916595477521086411430156620609061035223576,275659882268902548737272345,290170534095326230542199322,6302367047787533280540165331080621928666015222529994828315,769331912827599145859067521985646906953679222376540700,6302367029883692202885457157197470486902583835618971003421,6302367047789540603507684171571784311307546535586035968542,6302367047787533280540165331258891339985225723389077137951,6302367045595280851767065246105273203086816306336024013344,6302367047789540472839255273931414341371697281787042769441,6302367047789540636174791395981876803791508849035784268322,769333376871575879891475479215783108554617412587399715,422945898487747697485304324259721049468937333088906613943296109092,769333376871646660617637028093557299828673810795899429,93912587015092438739022788058285404012157580126758,769331913407472966865483086499653227228957031196305959,6302367029883915215784619114733445871557536688614061419048,6302367029883915215784618790135664050616545567864496892457,769333376871842663260983488648512203602554509285698090,769331912827599145858418375925097863237794682675440171,769333376871809996153759078556019719640241059537398316,51628990840509696090929487672981252236335598815391841831397934,9833260722108370514373012944572268914192121232563619637812,10029420151339204288242881364047508489695319840203120716341,2169098254481609845396737534518,166172485670591416561054809473175431735,290175845820747581702449720,422944691886563602003620673792013143483263105312677229346130537018,28383405302655686410503793507409987853082067443716356140638329460300753467,422944692573136571915226815270014338565412117439473033474399840828,422944692940935502088638563515882059337049191871510110006544738878,3464762925778426055138126416171849605785553130361669321920246558534207,422945697620638847628607070235820294192551619327810672352424143424,3464762924774040815446835199700017788781687809427567625721274311158338,3464762925777665937349856712285203374393484599414378604881122008803907,51628990747721880140065123202065709576844222463475996542937668,232516414514096059947821884547419680562440315061152833462829916147327935228485,51628990840509696090929487672900063170753444319701584059869766,51628990855487530468713365488226824655467859357478738493483591,422944693161629827211639066386666416429346212548013808266966772296,3464764572890044148965992796295060847283224354800313308886716432820811,6302367047422157871207438627974039745354338070737626376780,422944693088183781153589244354965921798203584125247113082474637901,422944692965566178952109410570445231384026702155427980244591880782,422944693088165822221380519239112912485840191556946839775158250065,51628990834527770112368777268453122792993074971400741615610450,290158726161244713024531027,15416493386689754300491601089571412,8852463575954201645023670847196071036676128194366114245205,3169277630613869799247730158229,11463938844615208295858180163580092203002014395,19489302102320920648484211232375632717980988516511451859840359066724314890514786986735,696969406425897053925368457537443566365425,422944691886548635860408418651181894486511186501401702056950115058,3464762915934606424968465765590484738414049377393421293133419078298355,188998433740696054225698436189643012307108403397355366174082599033905802123641554041940724,10004900222685350066509147811613103548218466991574638439157,9612581364223682518769410972662624397212069776295636282102,9735181007492953627438078734834649131901568906070324456183,9931340436723787401307947154309888707404767513709825534712,9833260722108370514373012944572268919653168209890074995450,10004900222685350066509147811613103548808834868323475041019,9710661078839099405704345182400244185554036956864223423228,9833260722108370514373012944572268920243536086638911597309,9637101292877536740503144525097029344740337478999410518783,422944691886548635860408418651182219044683761888539112526441491200,422944691886548635860408418651182219163542933721093815631741233921,9710661078839099405704345182400257484623244207553204497154,422944691886548635860408418651179460389364266420262582768652921603,3464762915934606424968465765661267459959312584174398353783540617095940,422944691886548635860408418651181894486502720478763416919717751557,3464762915934606424968465765661267459715834531200021051715527346039558,422944691886548635860408418651181894278516704620623384446259997447,3464762915934606424968465765672156495862923044753489290122131968142089,422944691886548635860408418651182624851363595121397765931334413066,1904773556778589679343894758927304233154927497323241580077535372574737009145031436,23071712963558640035279962514898049422768042492137046010850961437359939557455727045398,422944691886548635860408418651180596204302070913806323813382925079,10480949485119482045774714585087253304883840699187521118186942448339419002889280470722109137267481,51629088959152871350092789521467383369928835162434293709712155,30830530399284500837718460707810076,5709551623295813058546935834961247533507160862,85080895838114635157125880259350735648,2080011867345974132076659447647800379878178,3464771155511071326879381730525883354705642553912552656066548921052036,28383337807336295833341671552430989181581380270207701505932205747153972101,23041896886558697577210145881336711,422944894151505954942167420848085300512614693653050137220348160906,85859938357287872930096615714726176478220049072829546742405985638565863937602016457343510613840538510,208713946784002256839533280177427557264,696970071039894946382862043457019874257809,34805288373654612761776108930771858,3109834742898240070094595468180,10385851581423638838244436716858265,10385851581424081560124197320829850,3169280048465509030704834194332,274490611761449387114373332245171973024,310730685374479720287710114,3070233960267827496788071066532,10304424798714567733427097402387370,51628990768673967389828035646593245258347038895464614938848197,232516303978266996158945317932672336579080438848099421127850024334871704906699,232516303762587422821715664680539149406052152538856995220047503291829038590973,3464762924372085547196317305620649250293569619833404768949243491953663]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 33032179139742639952118336779493460169671689344041544691996576532803430803068464724429918462065406681234456756724839228091977248347062305842499279109556247306883377881393049408680645968392697438086314229997162605678461339444969436416284615330205662068571026079825928917551961693586573718181110692258532141627571449524525246831383588077783884261201394504411863949706993660657918848579537383284014177575573365160582370366798607855594806724392432178889251252503591368989610502150313931361356213116978202868246075476672178155286270024033741004570840547503184732302701979409683518650286702194603868854737664665280297370411379618266341849222984633015260202624919099087334202039585334145915163239576363704669266924018063524943188615075038687034934996061328995067561832266011011110048225532061812565283433407240406614578313418397296297166567156396463254743259583265460152222646244190891816381560057740380171276004786372587043600001831771940729610589467951550077443118065247225632344721687050401903498931923702490584651523848836877267741425021806372053258089378523036573180614927893387809385923092584956849493025553716737540245063775722115189152749988789324524396564402436588665990407508107614514688179400496317708406760774381905197123644035126586925774111088328596695920096195864512104055626710323450493935480928820768525990837282865405991232905533050881129958718412580593435437933444563160969947966200797065252276221396850759245063678229629608405663122872869671165295278255703951581030635229962152236585202998351486905434906417159499188377587397730243791682177866435008934654683367409301098696794135446390271058827016103812769949176319591371868405383312271228914380609053863441400367360534255706016396243151255092780286462497559011411241622273376003649582097559295758998335607985096064640583670209335052305424279742535053233768006322877791839304622888562500264533654097107550717247209986106053009737438521409978121109213312613628647849244081804962125684138473642015329107015262643704989001432636143116200030255211862542092039753466102264816431574256017091354263504648731004135252973606811722540151218204029667350515145040112128837489097072504162454849220854756062882170893848631144830224875040685429451655088106044641774342077814577446078012245698443927610468365290152728037661809422615187783345610633837666798571814374945419860485032861876754385080609242327869678720729155440454251641207224508457691901747476339296074195805761022301032644412259141694790997067635935259128605363717328707472050736388478145383956522505675561855996430832752536748780087143379553412164167931834762799682346853719285738105635289081215883487040628842182737624639550386168237403483562120632454896411939311093361642556584357448812327649394781584909779550526986008340291092278902409839429320372241859408564799717842989387147483609990538475192627445602008904528696965249967982590803511081400233021915963836277891949299003015198874043601443397155331693269009980268697924045824276903962655885926982159868440025536424271888949248501614889833694461928201026956621986303921554615185425380714659231506962038263069064760477561123458122133444212679305847687608014750729823847381086376287014783451610822833130763319379440482693485355504655122744224509185019761647495853615202581405216877889436781342272649886863602678140605289700892124580)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302367037191646409891117632640777009075566271419020258398,422944693088189771848889893930076215705126221679481801239415794783,51628990855475472857197933555386984923350336936668591071472737,575683852294921467082658167194691020101936748085433351644184243598216539233913055140342691859737262992501,310731423910779814789262455,697745561417670437550897375619158722730717670879301068330221481110,422944692671300096707679466563052730359490276115819712893177605274,3464762915934606424968465765590484737278125493609406834952189839027356,4576211425201859744,18421798565158431819317093642528166484890037413,190000547406407234614662866745721991950150750557984055938232120249917098085265382971845803,25962128096456822802563102191660206,270826244899466171747708080,30992789678531565426005931521191089,270826244899602522196094130,10127275346417555954888523551088168512201744139813426834611,232516414514096057938953091970950048513477451459233674578595757475225320860854,422944693088093986492902430698877365038267163013946006773156850871,2193797854815035705039595474977940144240395518147678940699654816312488215234882747,422944693161761539567410473179038982455868587788384654915699780797,127827189572650652902866074428154101924059119795972648245036784057264208582442689619832000,3783299521305050683868794793153,33426678756007510029065091068243139,6302367037191646409891117632640777009075566271418751823044,297431321127621364546645190,2436561008569273250905637694664,1140867973936884858963232451583679321688973776140972724060332854512696507919249024181002841292,3070215825937757376390993587406,85080896155029703065822422508480441551,85080734083975371739830841334800854226,3464762915934606424968465765672165135926045090951349063362522511617236,3464762925777665937349856935298103865660086577007627444983771226746069,6302367043769385108677550486531693331292039165870058286294,6302367043769385108677550486531693331291786964290925538519,6302367043769385108677550486531700585584916688586035997912,37487819466751489387737,36750202129710532734170,37339579102378276826331,31879811257309774589148,422944692548616643626971015776145220436093687804216621117872581853,302267762221753456221334750,276876482852898336198143199,284125610047548080298372320,280504588657459513487666401,3109856504005696967994166815970,3070233959382329738054484143331,2505892905800091855576773012708,2337507670063300966395765468389,3486192698523052831414101716198,1257864355311836881521593855207,2109703731620454446423601917162,28383351381113834543070012524458203452340554522929372191866740574558399723,10385851542738602906428448911437036,10385237513598046985390305850469613,3464762915934729027613660247493740886071549978304458509601505614802159,33507134947786305012396238086384880,51628990708807206525928762043597774742933127261017751434865905,3464771155109336720032201355885008282846922153853144144978448647236850,28383337807336295833341671552297103033316241253421308632617917853188664564,85079273245348761317871070309357366517,232516303317698935466784028189368147911412769254690142215863647958169319419126,696966750890602179998405235261374360333559,3464762915934606424968465765672165136737579192232301572961528739835128,2379065198037221758848170316452103603269163637269464338359418831387245470033423609,3464762918345258717593216099526612298383603714923788210618083250056445,3070244840157428127490381032771,154185807192010989274821678819365553506059129570914967261874709060177604956736282657336647,23193426248635744562072405953342082508952633496558421613195647982493607372221882248640,51628990804591831628872308422985304119811124549479085383134658,5709682288401640689646366534165284651285622211,6302367029883692202875486973594188434547179198251250527685,13381971624003563297959823989270695592199368138,22717170354137377332263135847034315,691536856231860154286297341609638661762509,1802636564730466371827248967118,2545510615751937194854595440079,10385237513598046967382504410754513,232516303317698935466734973357514663359174463283191299552872045424125881757153,696981372966463275720961035451447728975333,3464762915934606424970292865862407655165281856454944490374705221250541,70273907746766851954311701788178856373296058563653064467544521688380865686500105359936192075390561791]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 12803060550760123420515612971267435593575555083109268099260131757375798803330288300398934056103913840497608724334502234382716514782688160234857341451509635604164407801169444093523395042129004995200206872340744372681780518218094612355662557270921631059984748816586453008796860897010868583446804437568651694030339507391369804636851912557812458762052895346463702089254589263083622622503799894352709559572653189411894558454242314682158337900378774257724134668014567636580988256367460968168480892419382078540864217505693597728450800036101462384056648861528196533670941062243950688464129848618835842073363373930420924970847172793915383651519616028131522729281788281109251837205090199098484944100659413652627597042073836403260579381468544412710768881727643693352952991615020968502405750870452213097077511767766238596600268599794420786747394341966780158980254759189980871346337620009857084599486445154142030013456114746531802745406608039466731124101432571325743958210139537127129840224672953369967179270090148741959030409013899950182775676578508960806465054222341888600547191957506899641176120545917637023002956150807506694972385446943968649436494299885676289061655269340424594059325917089109537757993659983102620828637953758898293540687091576654870399098054794293602086686546681475808540885421183950267074990667290037280731051152405503917010006247910375097835665890439769066852697379114528141815186557384486741243887129902869308346729272588611754290529732105000326927776073379267959672492240304867117623029840690990654367857379071638508743735202473121561380035350196202870855773825262729661018686267560954909959489284890225683311279612512009955677580785218006213125501966308721006431956511312773736212231169132336015526648030971228782860144692685990074192405794632305391252551129013297850804526125828417895572440843839337447555847856331651217218701089025346669816302566670559531643625112292837161864965179545431360547457354360091716567906219976281485171442090764651735817092075092891567561556868003295566444077013384189927131951667481910309885135520622590402958093643200570938286754074187507444090303506341444251333183857895766846529096320119862306101955051038263994607886015748053401124990413575398006572608308957789407493392706254832291384432254188332168744675736257302153979833521380947611985268909158540804169219298418384249846839565485952633628877286689439208599317033333868204818780267156504669315994338139344414186164752309682396017105384930992635246258012915023366206862466669673725361163952714112305715130723698040786822285739589223359696554175227395764781124171574159860215406281395783069193554535504822267199403129203572406669657692566073183028763855137709121711607240739602406355904803865341054172631185074256189810018647837838356385950482937993368036449712256606321483165173331396591825719813107983683381625379172795085375008968573731286863420120112056355939250989508012761865943916060242426641425821016868818167197549836046364712920423153336923387246186937176561692560255604429759214804892797600644744411048538776045140285712834679742162220456467102117829632386141673475166233835942095100499029621607295396072)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [691536851607124102752367858209905695305236,28383337807336295833341671551717250985064964444348600410264172737313156680,3070244839714706269717056499286,769331912827599145858824073643235687028941306190933593,2193797854815035705039595474977935393913923146550039457155622236009691344395644506,2080014540567569833150925644613477519568475,3070159005391055660314035793500,212686864563107391414068152513990536797,51629113479084082252327792785330810931533844805745453718351454,232516303317698935466734973351665891168959870890798512805785998006348690271860,6302367029883870614294220592965450036727643811369452875383,3464762915934606424968465765590482079633618495365570784687290100887161,2545505770750833139860526411387,18600585601120942587113599606697196462533652100,305895129976396709213679237,769331912827599145858824073643236130003000654352920199,93912587015087786359719735552152847825977507884680,422944692916493396935515176522035698118084180033938661867083050633,1524632498217169290331974388503337180475018,422944692965566187722234348046350703045766360080176501373567020686,280504588423245939216592528,769331914522630018149115049625450846104908271308811923,304684728399037254392524447,3464762915934606424969196739634397514356630809089500090870083137875619,206050785818193509776291195886045441701,769331914477908736394953076527576471604560518393933479,190000547799181244607744203541344167751115869193391261823615962808612627524755524498534067,1904773556778589679343894758927304233065675515868850409554535552886857488191499970,1306842482686674560739539740471879649373893,93912587314548233194731769624695390684383076986606,8296868217137579112653237487931835615344701169,1236255013282332382241957145498922112009989096123281140,170826406852794190298802348745090346742,20040872869175833837170039673532160,6302367049979785763761103309940788653448310961651877981962,769331912827599145859392060346345962859139685835648779,3464762915934606424968465765590474102561495477009438400889842533805837,6302367045231065173748113132660572111410460233652694724367,232516303317698935466784028189368192523790208215105765987355779880501321183026,2931576218994883743416842465076,232516303317698935466784028189368147873295161416312413210474354255587768577873,51629113479084080824856867535348692076619775233980466925449145,51629113479084080824856867534050598048894906857896782609526721,51629113479084080824856867534050598048896973739922966996889551,28383337807336295833392557752357746562452114572946815765709448795881517013,3464771154908420424640327342808616953582102264245409171506240976891903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1622691953397876955243954205845885229355153362293474683104284334503037234180924572351452545723190610913941868079040615861387243861686825786336065341285020605996450278090149983072943192558143940401451999134053282151066260589210616511542923109142448272622967412488536545959133722486456251090441967909825391612015855358084470060027340249223608051877780568872618014469410167943538204917933267573072436736848054198200276456165247164933873620921294433989667674176544336038943451836351111818316169657653278602171965613809212610999828779136914563882945199524691257286942029249130410039772394865672436669723520983603265453337599143954084985262504197949116959096361132438328412392588164706000369421020611511826926471208436843709009590443685458635114627712687824699603869332296948094371861924027822653109206985508779857633973349629771524445450669269564785630267675699468254599574217786464365843140359355047188879420521671596171996941850965960483861255570853082927362395052389095679748924690111339734156195293677768115220183530730894575038921706813453976530416546854482139374916414257899185547114991848789215853275891591894672798974118684392792314307708035809539848178235334548355971978009875291779145124764447937252693770742374059115720919083806052103674396351937756952312770626347954331392952604002403525757219070126839791572299718940988360581439929653118776447840404730602606834358580883667716733268969765729861554757668503605375437494822633080193951109533656952321992684290312511944308291335399133408026685151829013154581854411020998881584033999986198829883063739042497803160968968397774928445355581949879681527388174521066698712545846154584852474278337412004985604664338422918933220252437176738200666282957039085504733840120570394179143845666743031589310177648888160546999236836837151055984088764088598072835189243909987785472480425351143053899347510276035724247458285357952324094504809129271632562559540035164261924382249986952782274779636895926597023081980854101619529177309378593758090017641285471850129393412171254939603373723255007180703929696296568822622751931100133745122166212559239578217225999765088260416882475172333815544850513466554711049718160491773419458380321582677086613738831978833671266368075344299965596011404876834993506725168251810184588547144408218022431179550162520559495736920458220288279342462752439043176318444813196616025371977297406511464412835516780819767775573365059644645196946235893993908045146120981734224317426244355611243261735034566443061519598413945703111895460283409182247781723687973158174737494106140606711720197870574295813521109663325414491282917920571713608983710449146291620629945436529744376569828683792096076299851049263210864368599498225874203903175159760117544965976396088033287099354820601864689269852173785398401371617553540671867465799354492297600373359151663657006258952769315703714581945479218250676242340003128444365886182387890354825982335077593976666195828)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [253907698650631608804507435111357591564,51628990864454938961560491480918105254135022251731026292551693,2387028900330870629520073469967,93912587314542915471442315698454643934210867638412,301056327482821820817911949,769331914701057760467298966389229994068584917082878094,3464762926379948932901491172306803879376924602574653328949559336153237,304682366927719370751422615,769331912827599145859067462558479506713637343286571161,28383337807336295833347659691084978984450449509979954881984745263978033306,51628990864454938961571381182652846355114300549426556605608093,310731276337051522263298206,1306805261544008486400668289806792209019150,422945496753236632372137016524016211865493567092213001058535125289,3464762926381150421378517040608754057770082269658784519707367610560909,6302367047789540543617987593486614741753615627594830754209,93912587015087786359670211900047863116617187340766,6302367029883692202872163335400118987174454011351753077215,3070232750899231981198634168829,769331912827599145858580684727986848262382436343362047]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 6836814599867098692557173749268113141586181781058914739302459249693633477203541184959619835775125530827215601210142036032322514226709587295155878071661805717516048465803704058665836637823684502601008448887907323614793951427031003056268892952295806168282988001896169802686904772596537778480705362735756013647482927370760545723608693337181066147005051843418731346238915035042283053019961991718492966637029696884879402232863720012664384304605501381830304593749754760143509525809739853068947818013832115891656240527814178320418567625118820281068386233543228478364672472556229824650730953332658683632101953625326444483280438630489792679289513839276954340078631370103144447281863771822195670221234437054778649795392052568840742659556279695293834412265852125260193110748972035327796832633758635728597859341928101129079461693510930694723057167501912698243279688219455079898874336662221844060291178177972654179714760521557778033687708338085479058266270652405275930473661853808249702039786912057036938685264660462928821362964678786353403276698354426373931419445143676493703006291839482082418280147833666410344017568885837117654150858407688460259047282555166933117007352458748124368008736542673559522127622128086378440062583861055982775973001519889637353056576337753815676021993461583866943814240557578671765016733125806850222407666747808311109484850399893721906541418149318010868620275565791080191437519748463913422425681806769524154667079895656992907760948429652922857553778988656802674571783186740245436653430968695070613635327892360013169420609176077852291267984000698277031739690956814309527060662157824995606249099013718063646885929957728694050482576654227306327792192247581001724324279722063552866600776701825111733466143213569096672353689230667252067118549537782179338283462169261719346048797647748974794562599540147901845999692962260406031791449247235357656440263214752911028337517031618614572600284531235822263264231481749830538576282947391614094402243876498278483994722906023916297746333145600022671850635559681548700257410491071707569251967302753368826316900882847829248919106420788791841988250551771742987939915835372879937077462164466686770331077182700494671212908615528879908707846081882331743325972460021611475869230474834839867594306212521031257500012363895106201482931159599129246325632604344993969389926809904510797501208042792026608361192214123639026806545513928930993880080816089553269043635264479727128536152428797739385821662258440841319476752965938110826158971269924761421972036980530027232146740510465838819067070482851265078378169739839968220961540498628191344433419626286690371808106542510915959140872640441788244877834870000111497372522396763320571760663168357740975060672514434014553654676357967485697770750514980992205714921150616149605673757560619777008537704925678057245238395138656661797139625168574178385291929239150195557079394426974975106966110387127492017990052921149)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93912587015087786359690024991209332063274542051867,769331915013349867660928694526540624310480903939076637,6302367045231199054456512211951695439520246763199629931038,6302367048883659541207443992023052533583288562109967020576,3109815400085126236027799712292,769331914522646360342709227273650261960810888005202471,11463938844615208295858180163580061410233430590,31436620992189586911807,422944691886548635860408418651182219044683761888791351495143600706,19064343278521745098076563453607476135218304707471876687366909973220821161384510534211,295013469470373315278418501,28383337887976867224611408453041660968124536134662993975885970076738040398,3464762926381150553092334358303375038022418599352363963502243737809490,295005499576070600296903252,84416120145490741490026515558602420821,3464764572890117690790830923733215012339853111117679852683910645592674,25476925075623961496402958776447589,18214425638172988629549299271229417048158864962511508206876630045052171847345088574062,28383337807337902943115236743910130631564346182980592168177753095457256050,3783299521304600310704133354105,422944693088174815207624037639002917566046739855841358217102013060,24015729820714597889340994504241797,5274020775876254605336801121710726,220050179884031031414600327,6302367047789540603524964946823304898994657220807609332361,302259497341767511475597962,769331914701095883390832075668922811706977287505490572,422944691886566595158973883924382044731963174993007032936091136655,207399393487858159985447579371075309825049354596719521341534197346668775217830589105320593,93912765731393539457897490904287008705211245310611,93912587276431290376297205371966674506487830983420,3109892780634776616443053847303,24015403015424706445376279420252981,93912587276431290700825691565665729249049885062122,289508606431176811082209369173243763368723555571614235927451418159044759434220,12750720922182514058752538428873075565306139704715339168139820812699009931787993215724668651877367,4327466406371152973905616169436472546580778131134861856545907024376831]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 163883483089237325561055795682617223353804346849754956535417145521821779786585998127869374054037094393312276202447727759896362582497348930077127828907454807856979146127990731427365974509919680179651957560062692159055943185356558954945298047109091728986267601365151832026905194817236674556688559139439376442567847552074583269057580636476103888069894813135675549506140955812484055800087601836917419397319750438888740342325975979500382424421628413641173560052718821245837932979748238878090405476116828729902920620685643484415346059773283513230454952592578716627355698056989868622333267755332184632101552635164063556735123885752367047659862531684923059571774725623243850104216305657011265400106166494704258067043782136150731238632481643861940935004297938855057947891437288775096271045128563853630433359197433544131370192920652847509863921118385527893566129131379459732864576093627789648058062551887094964354370624919595004745241891961147164478579722103269636954962306757209952471665286401537769683031874035313616091298638626717425667207115038966673945699878391282803880192693898699221051373442645464352360808556746463352111946735608801054908086904233954960425303095798237314644038642633625433868128541301023777337593489700980441248041920215945375196301467784117092542139284228705711882229689768072677206428444120926197983511555664660289545135258185886038936356105164698471390421154270666811950090819846395891307638477276927668847170584726007942791020043937108710755877556363236382597313942059386634033870912385217278648924120460425142416500063381446638257508385488539343818334193836316050943405749665272264909701355440262497079573454988096432289185014670342938695554445414912515734525911877902286752041752421534775294577684276368347490545907208899332248083142097837229916821230873365493208590789888930362894157956974975853708170946523034809773273636381537475740260638589028596223834889659685497529242519305833793394883555676385595356547113434297385545208419409415349385198236778355007968848517908660070951999323225688099934580388571126129904375876048937143696733043407628083590872727776628382519059869646502358947210232181449401557869093490736223106158663613725384317155308649300315540548885514004320785466280484858455839335495310005398256532739677871271408030808780159815991554811589744044853320576361215576021196884280765429590555826422466186041730105842753947704646651773230333591475061680726965415614863119468278012868905998787959158344072822253671519144649227517531249775784731846649760573762615767579908751711802968622451240335400865819271489783761308450836617028786246879155098601656549512339394512165087228903688260992385080302798697347051359974486868510826288963415542501952249481635441512371550383295911410255970703189259811132732454957577044051464661919533907384593428624574768881715719330680326804409315894814423867751829424385464696629044262032442048270093331970152706019197494652897279233807020299000305887503536953240612775673315391571678)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11463938876517491501012842452632624295696446677,3464762926381150532135862157580883519239875290599329049577670487356630,32026826679974988854583,11329998273769535584764367175291858516746712381,6302367043403028368547455521784268040925686314024836576638,11463938866548281532625973405854071343593862528,28383337892913380896575028771669821531356842413054706202705434708693792133,3464771154907856466282750242067343104645622841856644742236996852037044,51629113479075677190442214843082243058344016768747646118835642,422945697620572981767603997166778688321685141321530313955224106433,28383405301008575994027162231576669980637274807937857710396059748213765579,769333742246985207964825677560835116966498573055473128,2193797854815696301078284337469479811608628032952287699747352303412159411238254063,2379065197594741617717309050991840796805589376670372384539325209249013975927797246,6302367037557021819223843686710251881142464849792015316479]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9927879462309918932140660197330340555900869246045649106552987850491161206834997411323167676015388100260896195225859815595985225418156148648539859577600129837871685495700343188719777769329971093791786378066053868888929545771944487334005357782254929649096177439598679443169328475710366577320291637403876441567980913678464062021417709938833024401668145272308267386236864429504978050231571485764672747015676773310008521333341802568135459681994246180474426637449492195775089488180906359449069361530808349130713229232944757316314873489140629109147913686020220752754950375847220705483474287043387702101436724807967913272969873047876837040794758132755987006847547467191469144275871507188056059227027307377898064789702079585647066547808148276555271841727653038153236711492989470052101475676814787028290075701070859017301769532333821652159137976794295326378218194646424676991621785178381044187435978097749811860587972649909911548508554220594007518131765676991988128774902541890900202883667991103462713624332322946249987557731056681901530852185525167301396249613445678417099503907729514359661566302935830721537598411864093087029680892678380252487437930148946096387198008627662266735463992410066924764089489142996828348898663531674018980262169081983864952016496785253629107782968213475503154613873306763648684891565120280682862540581954369674641268237879543935710140308676941296313693875842372645179810847179002581522828121758016060619439530645303167893548674466304121130363181031415724989083955177570017746431769707560726240000833131739194375690694078095558101681418689332571769130543965131791446972300691173616366498859464958598564235087151320060156759391852511505494208350135263076027973313220854718267069050461448520393081328394710561965366059714883682680110423013265376699760359813300733815943903476258461529352675025353051034798858554229367116375942652501013386546184122085965608946800474910920227592671892488424152943410408284586202239477310921369898040006499428724843218474356538021055021035129287875801841821068781471662076067238846798191995035807021118324406882338871023608015175612159188561398372092909903420922933303413387290672424930462306240523186501802973288859310177678456497736351493608788964384135847748483729816839225362941796145244802823155274925376668129496751777307465447052744941898319843732700096816449850348897475736398900537530494775204760771617354380302093625112234183205472049803106059596100040222840801665261728075643555945836374818382213380224590602077003612104679616836809306022957208689669024725971372074119056629444776084074085606940186643606121437818519479186020730273889180057822063461917105188262830686371182396333264475833978054696384341023759725764062369863192384973810223953800705508307329495445991127560138902212235990946593305547930848896200727450835209366357574506677179595283794641)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769333742246985207964825677560835117200789108845491944,769333742381100023320862658542258004511255797498689260,51629113479073850313422774469375905249699379141317461665953517,422944693161761541758503268650321435705427613194901394770569246460,25962742190879372964783418978612989,190000547406407234614662866745721991950150750557984055937258316997306888132020083109377790,51628990708809399046129833004811441559216227763985912842991361,1257898209957602933970867894020,51628990855488991970383364164930775442677370500286338737420042,3763492480381408793662777603852,769331914701074100002437152467597664116873413218580237,140913258923844409327661436373931177744,769331913764284890041973106287872544084729548152026897,93912587015087786359670211900047863072633769441042,11463971549606241892137456364662069516706297623,168830130345964014029154641981404395291,769331915013126621159687962599791509554232896234239776,6302367045230842100958590307619509479576937012578384918413,6302367029883692202872828355293791526001390448805669713856,6302367029883692202872828355293791526000741884279839995854,1047160340136428375519910998461697452791147703658323874426809938796959629521178680667849832447]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1329827909742886328353170159597937273160619191639615835321514434523992748035996556115152710813472131000662771946034700480476280356754836886205591091339582954482446181846259027514740905443815539356465845181228953532645503083220712004090958072934984100423509478844567384012352643052599262332751189696547271502930667103740125101192226262846628279387778213237130341730617746424307916248866722482854778830578679361735564081433330044307352400866299255889426542582225570852006327863829211420033395036336952463701582812560773702322625419174906280884069114756878357429354027814818095514013772245071706707714660437546485852132283419649745522203731206210346639619118221988937416889608638619163000589157974687933659547040443165968395855787017569139288622048823858482002602637604763983238174494987139295408804269726028016170500084448262499676754310305021136728568320699676504779149173905013056146438352159724473555111828800048401817644542214870218931556289641610869443444016928714769771665960883177689204115744777526911750231804017213254734219427900847120522407237354573808319304287232497256413389592415005741895341836157050238269312413469981976008721532553198182050066465947480461922840044021660092153244486573416959632468661313774547544253097757815815567233970841563848728259171193171501260719838126557096673936767444787869360010126790778001160650289415566087302738007978276984711651692465253333439371952229040425125035508569251601726824300448706617168899628420769852813794304316020657159075754577359773193319849839926966941512719803279598286181401321230475255668887440260790977824051807859057784015791121594358704171187080189565704202385439986976124260375022620512012104244789037275946318873443560164599580286700553602790755268683037075210454211736347271717704555228110813436798503844184937631603827981295838414113339430194420149912735652228588690762695947348037077919031197221951219841859314262159854591099668220591858165655215503644220620966369311984415777925261595402776324836822198930785674087929382994134849758458477335015184867585392833475038818918079671180113898803443144903876737138582542438822168783005013561257068483834733998028443988166528792233345486169155063165823180191892087287826283548000427407912326858760809794461814457436679649502992571239932811351370681402786225744115980793166853122393365865447376418826145320161570925758720501335807669968472050060743126582640664011954602491504499671566730749166597383976034323903457952975745746620079951222120240107217984420031993064737416393859301498351050130274300141284402778787190429704433876341159376182401151363806893847781172992742549364540552595972190074125275402379725572565410414200556381246441721424667989404837891977766344352462495516162720057290524665968711569997425413205637187456180038496289489122767525156454295297235752892571403806713877561035142142848933767946407283618053997447190004035909059610)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [12750435730181541317942748529672655343804806272873086445588394451429761570270158851492032824293490,6302367048883659535761596811994245479866160320561886312605,769331912827599145858499555089574160888762436240226462,93912587238344256810380435089056583822041062619295,93912765731393539457897476396438582887412657338528,11463960660570500422106625536674631700123531425,11463938866548281532625973405854071343593863330,11463960660570500422106625536674631700123531427,93912587015087786359670211901819597233223638497445,28383337881393441943600019690681642709937549702938193420918046161496225958,11463960660570500422106625536674631700123531431,51628990747721880184666613599045895546143252308372324900714664,51628990828550595307686963310465652518615404399973095112489129,769331914834922130659656760902424967962032499286390956,267797589699161928309484100218338265012823081282163958723245549608009458301101,51628990864470650282600431371902699103961462437048507044247727,93912587015087786359680121470895049021081255196849,379621155274132930663102649,28383351381116246225295424630798145106064021526019092490313400854926112962,51628990840523216274686810064251794805391401376895493123389636,422944693161746574887261163467222945797298292104512958493388748999,127827189572650652902893042607165221143498605237767326628940584876976783924187371886164190,3464762924773991808520083454168343997101689909992351019614688509212961,93912587015090444897029110684476048301570917710161,310730685662710096439949650,206050785818136690262823364704502659412,3109858921414632362676747090261,290413232128264357631507452513652574891562534451185251071783120113371412478311,93912587015087786359680121470895049021075349256553,2079954478262417318041386334570,1904773562521570642368450886921529472008613713080999720881448178962555844225710446,51628990840524312980619843210227924468876089446091790111521140,232516635369951174829150390912867696010022317162187316125980121452987974203768,70273740791289778602552815156409972076118055210726464296770603814334225994744706827734714070283893139,422944693210765475357081291900255869181098410085765526784725793176,51628990843516371360217216000742740974257858662619728431069599,232516635369951178846740715821063398239264552981622828958987173003882929109411,51628990870457693390317736137834229467110206058252637037705648,70273907758993048341108542946449469278151518834770540925773877783887640745221971406372881203156793809,15603927260779090938550161298408800228676739162500414580993559903705861036381202856447]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 141670366755032254237287491868501161735166645280081605542299363826280277428112767610996560323466352398156133149774362429244286975296025779948286696531958800755426705823720248805964720590327929148176269822316062516311626449872811035014541778910132986113064523984274256038269423691828932603970508218385895386849085159695248464531828869333855547954275243025138981463688338900946068321241886876114618551093718791863009535405538418345779395852474589250968031679200747366841212363391101121758278825524069074515790371626211109930856218966738164126733379349959169620601922835021606703626413118604100717086614660699048277277438971901435043497779781577419558678200168805304038025940689699410038520289884476916206496561415103454299173116691475492700836606406167316576468764774317724732540566461861674353144958161002935414236574768019211173597119144552097412299320776639044605832234972025982220463392384907388130396432555842310414958282713889519543624738007250479202429208725010382859797997404028209397102567842273334870543704323184068960193927188154390439360208291655262541636040663014973387455880952060638455663392685698401819876871095489995408786077089409075823524237828543917588864889404527505249098873516173949876195380422147929856846998312303925840872465697089746914620178643955529816278912343156217101558173613391300033174135942367403868875284087758196178114645136243851345996371659940529128033581189057558804745377513927959433593178089865742357477377950442157129042736246486990529125168190148847917815300841343488573954062168867349339842958092936317962631640441864735213928173666447921537441179234022731079254737319791318268836304824003810935773133082907931352138832123537041441357243340475052140829308235032976247828162771626409790722282216010786376229491722541236513122338577127187049776052825634880920650629435512894542269710469771729163020920637254575973225183226429534510467513493652332699608938744803518085553604257744300313960215867007461536917557822400070771285104226430937240400887535249020000804862975203387595416204765190823033283250183716669082290187357990770208121107616907312798936116856510185302166586629584806021243561827638027079096983365500724569526748143505838450203500824208758700682063387672944456331576318852987746127604115564713149296576952597814989014821126512720450047610029044981358645634257750978823375987121449322773270536512041456837775528507149841372125102342246623123734060763916939678636810634108198739837595360208958001054663175815373690282552807083805414211004001897897033703429040778016417000565590928896479950516262735325248155590511814366847411982927911230702684807137471363820015528194892725953571428715154574862762540774036301650938330318104521805060056085703521775738545785934200736472450141425179039194242062631319867673812782716612523185797101850425392468905843950087904094344537666579848828672276939568682113351675512116739990518909642434441263055697076648421465916674016356)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11463938844615208295858180163580061410233629538,11463938844615208295858180163796337552883235722,11463938844615613953982788469532775903942458349,957903625628195624260326562180845649654755529413639156,467946024609929981324117004143905259600773156789923602809629226883290016610730988037448212905885159063648263102905343]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 7998247692556460599629855323214427283316273375849504595972419599443445559019741992837114609458210282873199591943844645861627740376563832565581789087072635181763075091875511312969712767643816414071108064210764457558386357142386179220536764401296634548166224172172221478569051325164299098597290035573922310959838044250954087771550017911105022147106330863643131367806914207752717686605645226899420667997096431589592237903082142939088439704780718603835944371615496960100021206945637064489169897354529439702056889606235695389407501549745247672889222732800887901901699955054720403479983510086459889354179037143830786870639952751739134864628067215877765416431164782320126153676971511648646096149224000591883935312957042336245527783810612110705850613889871726959526724183713775675620625039759862652611360309168014443862291477080334684573955437000453288488995218040692582078963497665220128968468503566787215361171461728804409990115199808459545838395918441978613652969101628890435993413048748320489438334135076440984370484504458943024149261660936364778653991598907899769902193363932137768513178590677652134761224418006462319355531216167903084667604659251512431300633895013049820675270474313054118447333667777205590703476496279977736150927472671837797386323995049450209196555070140909561939992562670772030908294397097703891139107426301975270945260502217252239293868411638266915824339547616461639311939634692070455510584895462225787075299644158321532769367191919662768505249576479994509785300770600332109743664436853168191287536943761641774610504585835349039140634388846532211261394233164736336566202566696044031628244962247533107817457463405054043218929772334648842606907712780452636779373258136837028402350456921373751165505744889049318174097850515703936628881255686329360642600899015673759261313377203838250196998455327714698281564289938759129839274982578783165301443122883331259006269005102870264598381056513064290355912520571334109787617855765344000104712673097887215142729224594228066133591253218246404394998309161631611323474405505975468351037422894027066943553412457374783316448463555040191321385463671273672361572816337183817569658907099854663988517752290241293524889760273699895554126119436721004161712754481000035019942010924909002501864073225998704959334461115888627065624444766453251403487654128063731626605812910780256243873551413556202066297521632420399087676606552238238114772768433495257141926798378265182159179279028280151419355114618990301359465547693432270565586729348792367144017148631323191019714039218811553558075272170780823490435629033685595313288102150257070859162233023243056394347776681248553140568198236254979322826368384612439960640468251327879086757485043928375385795783265023620334543190267549090103832763000826994154508604575123189995526613501809740910085514643626292954)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1399406597243067418928000508249519215131734]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 87 s22 15360 (Replay.Compact.unpack 87 15360 243100421783953789577856925959138532719581796042240343001709287707520422412146015089835445893978478883128693582132132795766442650347970045564522698545806090043745568396671761112295621833823551018344884008825344181616207155682600194120198499115955182577584701013957605072904087990000071373913948155631517582112863422906058799251080249721573442351821001160999158523262118834221166580291206488649201071724712371530208875781102617278927262016191601986499708909540933)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804171798923630174915046576462779066772488448565539509353648930510864384 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15446
  rw [show get s23 15446 = 232488804171798923630174915046576462779066772488448565539509353648930510864384 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (232488804171798923630174915046576462779066772488448565539509353648930510864384 : Nat).testBit i → i=41 ∨ i=65 ∨ i=112 ∨ i=152 ∨ i=157 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804171798923630174915046576462779066772488448565539509353648930510864384 : Nat) < 2^k := lt_of_lt_of_le (show (232488804171798923630174915046576462779066772488448565539509353648930510864384 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804171798923630174915046576462779066772488448565539509353648930510864384 : Nat).testBit i.val → i.val=41 ∨ i.val=65 ∨ i.val=112 ∨ i.val=152 ∨ i.val=157 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
