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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 90718904295555)))))) (.fork (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 39033266823171)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666164741))) (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 84122371432581)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261243017) (.fork (leaf 7379454313395251101828) (leaf 1138699)))))))
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (leaf 24740957888517) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 95118293082253) (leaf 95118293049477))) (.fork (leaf 7527046280383705464964) (.fork (leaf 1171471) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 82209907429036952849072136))) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 14844950634499) (leaf 83023128322179))) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 15944596496389)))) (.fork (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 30238247673875))) (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (leaf 118208171548823) (.fork (leaf 7896026205551422750854) (leaf 1253401)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 119307280507029) (leaf 119309428072601))) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437539397651))) (.fork (leaf 50031738724379) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (leaf 85232590957988797898440714) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120409073885339))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102815008776339) (.fork (leaf 120409073901723) (leaf 1286173))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506572230805) (leaf 6936696433977169445004)))) (.fork (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414155484147122316))) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454295))))) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 52228882915351) (leaf 86441664369572614550798350))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606352326811) (leaf 7010483411371519295630)))) (.fork (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 35736342749201) (leaf 53330676293663))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342732825) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357631641)))) (.fork (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 88521357598865))) (.fork (leaf 88521223381137) (.fork (leaf 21442960056323) (leaf 23642117529603))))) (.fork (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 124806046703747))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 99517413499043) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (leaf 30239321546787) (.fork (leaf 30239724216359) (leaf 56628540153895)))) (.fork (.fork (leaf 30239724199971) (.fork (leaf 56628540203047) (leaf 127005338443943))) (.fork (leaf 127005338427555) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342))))) (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678565896) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 129204361732267))) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 1417261) (leaf 59926672416811))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 97318390292645) (leaf 95119232770189))) (.fork (leaf 130303739125925) (.fork (leaf 97318390243469) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 61026184060971))) (.fork (leaf 61026184060967) (.fork (leaf 61026049810471) (leaf 131404458746027))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (leaf 1450033) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 1466419)))) (.fork (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225610002451))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133603213615283) (leaf 133602810945699))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (leaf 103915996995749) (.fork (leaf 101716973625493) (leaf 103915996881045)))) (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953443865) (leaf 136901614280873))) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 1531963))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (leaf 94905178124558541550600218) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 68723839311931) (.fork (leaf 68723570860077) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 103916399665325) (leaf 103916399665309)))) (.fork (.fork (leaf 139100906021045) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (.fork (leaf 139100905971869) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244527))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527))) (.fork (leaf 69823216705591) (.fork (leaf 34638576082975) (leaf 69823216705583))))) (.fork (.fork (.fork (leaf 69823216705567) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574))) (.fork (leaf 9371810785588483047582) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (leaf 96718788228420168508112928) (.fork (leaf 42336097181701) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 5302198343) (.fork (leaf 4899528711) (leaf 5839118407))) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (leaf 13893181639) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 114912455614661))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119310502125705)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202))) (.fork (leaf 6107553867) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))))) (.fork (.fork (.fork (leaf 14698520779) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (leaf 130305886871749) (.fork (leaf 121509793849485) (leaf 44535523139655))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (leaf 8265082710607389065360) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (leaf 133605361344659) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 52232641372183)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 1794139) (.fork (leaf 52232909840411) (leaf 138003542139083))))) (.fork (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003676356811) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693))) (.fork (leaf 139103053766813) (.fork (leaf 123709890928797) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (leaf 69825498701855) (.fork (leaf 105784551419033653416149022) (leaf 122610245099679)))) (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 9371954918371161129118) (leaf 1843297))) (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 8302034753247350751392))) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 8634112179769926238370))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 128108474179749) (leaf 9003074085041039229124)))))))
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))) (.fork (.fork (leaf 61029942616135) (.fork (leaf 65428391780423) (leaf 61029808136231))) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 57731273498665) (leaf 57731139051561))) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076604459) (.fork (leaf 131407546245323) (leaf 131407411765419))) (.fork (leaf 129207851638955) (.fork (leaf 1941613) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057823917))) (.fork (leaf 9298226494919463764140) (.fork (leaf 1957999) (leaf 69826438324271)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 140203907735787))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 9372026984762366017742) (leaf 141303419363561))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419363537) (.fork (leaf 141303419363505) (leaf 141303419347153))) (.fork (leaf 141303419347121) (.fork (leaf 141303419314353) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (leaf 8255348851) (.fork (leaf 7852679219) (leaf 8255365235))))) (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69826975260759)))) (.fork (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 2039929))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956299961))) (.fork (leaf 141303956283625) (.fork (leaf 141303956185305) (leaf 141303956185273)))) (.fork (.fork (leaf 141303956054201) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (leaf 67627683373115) (.fork (leaf 139105067229371) (leaf 140204578857147)))) (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9335178535360133824700))) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 141304358985967))) (.fork (leaf 141304358887615) (.fork (leaf 9408965512754617893054) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 141304359002361) (.fork (leaf 141304358969585) (leaf 141304358969569)))) (.fork (.fork (leaf 141304358904033) (.fork (leaf 141304224751857) (leaf 141304224751841))) (.fork (.fork (leaf 141303956250849) (leaf 9482770506746634698944)) (.fork (leaf 3195139) (leaf 3227907))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935))) (.fork (leaf 3416479) (.fork (leaf 3482023) (leaf 3490053)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3326221) (leaf 3326223))) (.fork (leaf 3457297) (.fork (leaf 3227927) (leaf 3277079))))) (.fork (.fork (.fork (leaf 3326231) (.fork (leaf 3424537) (leaf 3195163))) (.fork (leaf 3244315) (.fork (leaf 3326235) (leaf 3391773)))) (.fork (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3490079))) (.fork (leaf 3522847) (.fork (leaf 3424553) (leaf 3195179))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391789) (.fork (leaf 3457325) (leaf 3359031))) (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3359035)))) (.fork (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3522875))) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193))))) (.fork (.fork (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3211591)))) (.fork (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3342663))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3227993) (leaf 3244383))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3260783))) (.fork (leaf 3285391) (.fork (leaf 3342703) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3449251) (leaf 3219847))) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325))) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441023) (.fork (leaf 3506559) (leaf 3539327))) (.fork (leaf 67) (.fork (leaf 195) (leaf 10603446279)))) (.fork (.fork (leaf 10604306462) (.fork (leaf 11543830572) (leaf 11678048302))) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12482723847))))) (.fork (.fork (.fork (leaf 12483354682) (.fork (leaf 1105999) (leaf 1695879))) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 86871082516496))) (.fork (leaf 94567664025616) (.fork (leaf 100065222246416) (leaf 13892714512))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123154966773776) (.fork (leaf 138548129792016) (leaf 94568603549726))) (.fork (leaf 95668115193886) (.fork (leaf 100066161770526) (leaf 102265185058846)))) (.fork (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166))))) (.fork (.fork (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 100067101294636))) (.fork (leaf 102266124582956) (.fork (leaf 13892943916) (leaf 116559775957036)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 100067235512366) (leaf 102266258800686))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 102266795671606) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966))))) (.fork (.fork (.fork (leaf 131953610063926) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146)))) (.fork (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 131953878499386))) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 14227767375))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14228774996) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))) (.fork (.fork (leaf 16912449615) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916))))) (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨(m.upC 25 1 [24, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 38] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.upC 36 0 [38, 44] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩,⟨(m.upC 55 1 [53, 63, 23] (by decide)),⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩,⟨(m.upC 59 1 [57, 63, 51] (by decide)),⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 12 1 (by decide))⟩⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨(m.bitC 26 1 (by decide)),⟨(m.bitC 26 2 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩,⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759800330,28589718409228,81366276542477,46182978195470,81367350284303,81369497767952,310099059052561,362875617185810,433244361363475,362876690927636,362878838411285,433247582588950,433251877556247,59379802542106,332092513292315,464035519238172,94568470122526,367281180872735,376077273894944,499224186818593,21208797218,19596021795,23356477476,23354118181,27649085478,55572729896,53959954473,57720410154,62015377451,62015639596,57718050861,62013018158,459649822396464,442056560644146,477242006474803,512426378563636,24430219317,398961164933269543421546551,55572860984,58794086457,55033827386,63089119291,63089512508,63086891069,34536232497912903700543,239718501879872,459650896138305,521223547293762,486039173369923,21745864773,25503961159,29798928457,21206896715,56109797453,59867893839,64162861137,55570829395,208930563919956,208931637792853,552014168559702,486042931925079,552014705430616,552013629591641,34536448719079703908442,244119770468443,261713567125596,244119231500381,512434432610398,525628574109791,543222907768928,244120844341345,239722258862178,244120305373283,525630184984676,525629646016613,516831405510758,31947657319,33021399144,31408623721,33021464682,31945494635,33020809324,33019236461,66311589998,67385331823,65774129264,65773604977,65772556402,67385397363,66311000180,66310475893,66309427318,67384217719,67383169144,60941766777,60940718202,56645750907,302267762492004626020765820,274909317206141,274909316681854,547622564827263,547622564302976,547622563254401,556418656276610,538822176313475,538822175264900,538817880297605,279307900129414,279307899080839,261711418069128,261707123101833,560817778692234,547623101763723,547623101239436,279309511921805,274910928015502,274910926442639,279308974002320,279308972953745,270508584964242,270504289996947,556420267085972,560818313597077,552017925607574,552013630640279,218839483159155665702949018,379611858025047785011482780,25962752060549764190518612958613662,2317670402008590994683928187041,33945864616760112255140,35421892403824187412647,295012731564574974149791913,2416686261896018120986900336810,2505885644570463920013420826795,218841106616742743149580464,27451673835331179581619,295005647204103767823323318,23909610725211147210937,2416152763,4026765501,6174249150,10469216447,36780085441,38390698179,40538181829,44833149127,3490025673,4026896587,7248122061,11543089359,37853958353,38390829267,41612054741,45907022039,129757137703128,120959970414809,120959969890522,129756063437019,129756062912732,411265941475549,398071264547038,398071264022751,411265404080352,411265403556065,31289353326164871090402,33650536567599693697251,394124871286943072905269476,33945864629959086248165,472847183614182,481643276636391,468448598135016,481643813507305,472846644646122,481642737668331,508035851194604,516831944216813,503637265715438,516832481087727,508035312226544,25962752060549764190503219527389426,2525699939344351588937154597108,25962752060549764262585005237047542,2337514919485463383937099796729,110874169594,86178107643,26714110299565811962109,3109852885197285618142229631230,2079954478262363281442927644927,2079965361398734984301899256064,276870726549865660946780418,111947911428,110876397830,114094936327,4209126706414113260082641113352,461828554846805744978694410,494455678061052546466844940,2060145022143449308805405741325,2476177510334592010144664064270,116243075343,301056917940763964056211729,20852783344124462227777016631529746,36750364204313750999316,461828554846805749273661718,278084965896596592349352216,33650536567599694778649,110874038558,1709784646780773366659653855012440492937507,102284431652,3773395991840173693419877044517,696981374102783336584288512231770890440998,113021522218,696979375635865440794415236090395668844845,83086161844304760700203810415336296752,478750269027835068952154417,102285480243,3819501137640591669,696981373615926277934134157719443315626294,27747218134252147839288,2466236504464184582819367489850,36750364151517326020924,67797605706495997883648211980384342336,3070244840157428127491185905985,680645826161727554313344698854611398824260,85080896402656397139494066357909393736,301056475002715806500065610,111950074187,25151356591633120091278263918104909,3783299521305122734857978089806,102820974928,98525090130,2466266734841771506305476989268,2466248593722380715915632447829,297430878405763610013012310,3169281252668854067275066937687,304684728327017044555895129,37488324078818037895518,25151356598886822673028006196384095,36749643318274314441064,86177976681,301058836456188620449812843,70456386216624323759461067773664432496,111946928497,115170382194,461828554846790351815905652,4288379048182891887777912721781,250273620792726850219020663,250275687080264684822008188,479958604479581744309408126,70457359891139638563532955323616924033,301055737186998254549373315,308312981975986514648043917,250275686593869301421117838,25475914766627096899847914417197455,25151445798269497118827035401425297,2416686262338794028548527788434,696981374102783355927101626065835537731987,25151356598887265412911171535933846,5442024322761155010366409076770922304057414040,116242878873,3763492480676610742045980365210,3783299521305122741453168021917,2050247543801734959974629413279,75641229313521438898488615931801990417479439258026,253892933046530587658666959617190629803,102821302700,696979375635865440794415236090395400507822,3783299521305122770042350047663,4288379048182891887775764713905,3169340499331282296842927215026,2232389915081237018722352800931184092352947,111947452852,3179160593728676871368181158326,113021063607,86177518008,1742416541228053377724400618910019803451839,30551086949543556977088,252574172012143963326764137239027782090,208705590728423706478625870187728933339,149815381781605687146129068085639420853823671931367,20852783321153248467716964439036392,374776154674522877107835370,3070166259093691429063660081643,2816347696956566811938239513612429235693735858311166014640593444299009445877191167]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 719569553662005207230610289270777869492983706491216725931735687405807880463849886601308364403838725085991892371767495089355734750535327154060575669828433932424111132410659489829036355302985815853943922651316933902175062299872198748042095321421702188876857828486167844902756574715069930737439247008048703255051156225290785166806763052777872708571744919535501053502982526893869666745967381241586520357786461092752966495757203294939914192680030149714819574688635404638410211781936289285818308012162866579375792291338622259423970652184648021902116793522395006300819177994380674915747027564921488669400541619132155095676591419909636367842593808911267650458871416194891338391277140720476909142905951349350003992640635607713834044893681965947797142395635622888621588903358838839812866044476883464408506843234256922823238701791863064485853030631931396801386557018187166484838641381972079859828566340796402308413985424931627129837700322837672322120533972555483879093552514551638660355800112770873811503113418159599486357598026693206121537277811973542498120192414274198234223643142347369860214015738541569490335659978007470616150490127829224675612051405099872881843122921960785585749706676695564265074369033447975894855356188081247930430740726873657164179115542393793195469877992732951305472878965507504820715642243138064857396272678609163542881042349743709462450500105566224785562622663569536262002769961213397779846653419965421446529776724961078923126671534646050236599789875961639526476464148368814081014999988374867775892220445020329852341860962562672851830231689813471404335537948992599972810529608394395749215977540797035670005681819378630915384736730424950946623611183075468926799019924215117555079945793158054972487471246206780019164899541217570841453287830014161532186377491236813904443075023100637729051158038601414592417343802964072763363323668372673389721332652108025671133860093240428167048713837996110423110810191657292623177828391295030862340435942185492211984838351542214441563551021763356076115197054470018216427534415603468911987375382939870679086943699269218934254171512552236780911388390021652753596125388253923410518810756567002333034422342144077835441012267958374733035290930868846686186741668762714219510982768368598978678162288707258409735104404701721331138868544690322965950726524239032841041251071349291477520169806517762908625192397144661939626659225037874004529308620588324044437677644723088668417698023240661548846903010671015963551289963006783577367410556675120295688436326967277175041744827160787422623871794244907465198777963722915251614158288043257736765477103182055797594387712569009727723866219826244017435918874749066559383455367996407694653847541635075397552811029984204065400629648444823424081002273835834003216323725002951417740559482101587079198556370210932613035782926250166659396310805528523769885025092686094568969731141890460211871938695171390555139291038283581964568657549000165512949121668497982302673188729736017780604143890105691041187418259749048413880700815485988049668247553693288796272982722395484681588844137419588947044081291240675250399273126790331784356281021491225887168803727814385222984004489295145748078425416142313245980639980015397305421334476705865575103909290485039765946153695355387069977814466628972471172194531102666675542717632008850575435386725170121523685981661100786475850928325521019238120880797840150407648709571576696245931974535626246878442291744911826223984309001127018341321823965545478388416832381529845123826728728927727210524288142138147960469423549513682355003524822016531674912148297469050125536258929437091201534620674111063324034087924146629328746647752651561807495642502425763638565689155220019458376363257244713459470187424670575022344586419772864583441921238622699619221914444943607222064892077128757159145951169471768354983433928611831030518025092362453478588951498590167538840958781129459359841204293950265522249437520497343340614981567424622797736462442400135722709004286585699829619303423844815853916687736137318402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [114094019515,4080405121582948001594859852732,113020539837,110873252798,25962752060549764298607203038303167,305885979634672033417991104,3793203032468739777818263032769,302259497341767517918794690,461828554846790343225611203,2416716485041508486718147040196,696967412583903376551116235834102146798534,1328613907380509462449221802106374469063623,11463938854585229570561730549737822199580234700,3080149569840360739476367479757,388084079850297972158829518,34831632655246777521104,25475944477188039748974511996179409,3070233959382329738058779628498,3624823851101936661010415195091,297428516934256594264888277,696981374102783355927101626065837685216215,30830530401702795198825277953577944,3466348180898822679940456747994,3783299521305122770042350179291,32470161148251430589405,25962752021863695096846731642180574,3783299521304906568672933286881,253903156381349691753352912505582621667,26043881735241000870702729293337578,85080896283817780883480220993607144427,138253991942917700901246200487795954670,15603905021463160571000818704473522538846975856498709170383251510350575812819704288255]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 266205288242630386778393289103332756551184832014109458839214213659368796744064696679522758636571509583900400206583292490646247484936704611558581191825780272752381705636861341997289847750152825915412359105884741656942500151258202750496880928060412092914025494081051808058009840877757209600554080929906419699319141700342162127314385958589027500609021325657277480371321241705208788917739887428311594105575930013146805798460195989474216849931410164640932157977206226361294259612790992470960402138880308105287403614983320055319168189291399617782118303191519083782919954140888153300320358162685255631340555042750213368623903717377063245671710037857729637243366862764761172351415916855448094311716747899691560643159935797178218264739801980206957786139601671049114229613094704992030149960244474644862356375557210312872101605067612623639551442664320602162869026819119375177250161711832203912880160043160162069538710838644057682927307550309264673683168610561114396334137797984390209883022618267230325759556852960982998582999257398340426168983812645581332955679319943334691000790831901971850670379018856883862234804020252659393957158678739891114521403017669388719614429355533849999627096938159672174395763564366487563153031113144139636539795599707832622188793520564145668304163037428722932949332610087767265087962832582912266534415462325703688795989696968644519501565203152876694141387862103643762845778461786416681675238785436945317066694261606709620917537724179058032276377307725887031607184800134619840797004622022173060138167436876418557955324071908884863456946544133794668751574092016343140978794011924650235329301046332591100764356985545027681699699522277536475925530812318534174546406640429496897756904583574152707276160026694793246241532505243625322577622712701167412716921518532312250024884432975751101866901942991059436222367279157677261460807807326587610423498564719204749124650594801384715390407417618844486244873923027892424052132823511727881733779159338077542395623716984189044350706663915585772800591850858983436099833812103873431553947053959399081841719345244359858642588257513119088229986807837203255622631285383068102502082766158348609679513375733229659710157363305106190353550139530858885489242466119221068036456509919770628540535651226144241459696041541189026506888841763381848006940445723167810286720646087951317293134581152527529536245945445632365594554650570698320308217398945912700329289512401253729269653405657166303481747871086605885874430617673096572316316925579305177386676766869177588117245886439893445015465196763318983995405087239325933063323096607768085913851576456295283440952001867739213721803938922303451891978539269764312884236430932304951501780786458163117978684629362344843438810588494360442284037689760480962562241748400323125638180874311014342361603191157182671335789324791781445877634934115247452092790625466108323194704460269042496430936096921060800662584953101376117190967282915869648)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [116241962083,11330150730907147903181079013224101814379779229,6302367047056782461874712898433028103152044505024873927957,23909826915584906827035,37487134778853996598559,35420667275173707650338,26861378024972473799972,37487062721259958670633,83086161844304760257265753474571834668,3773371812585659403318149387567,32321614270791040505137,37191986873674107360566,696970071039894946381681397786508253992254,37191554706249824998736,102822352210,3793203037191682791817545258323,270826244341085788651361620,253900722036519262069841335454448719190,3773395996563116707419159270743,3763492480676610709047746139480,37486702611429177890138,158857918561147557048550592048590427483,459410703171527897864082781,295012731564574974148908383,85080896402675740690495679971961869666,422945697620632844874401429329518415210808191862126946794440267250,85080896402675740690495677771059336691,5709671416650001142840272022768066078206072308,422945697620632844874401429329518415210808190090392795006838445564,10705348682628069313143565797784748380329907711]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3581120306089069441791494949013603302155225139862649292197993643403585636251678834011733859650467323797222291696172748613935739826683138124344111060424610731795712185141420960133270862503097938963497215702590931079767969747891188317187766830628950439672640094345214020064777100672897966243376060786364874613435551657081915342725400934028123447157740070299760086664548219507825214262433954255506718293570179938115674221639473420007072490047470711862786490857639308280206319230779344769229787985451155526025758939203789897751765131665474345963102515998998062984918069772979420134622674792124173834048374877425568939261609012716281836761309222335513121616895632680037407355743150176589185783862118828085449250299020125873778581196340566769765325159258594067400818419606783717898145064467546392384293016522171896363767936262516841764822660542543817031611814631176471313323811381758173597803099975915682853099446226143172825195024169144888938259972093349497466710916338871762969447538408244517708955553210699673325339715879301381361668637473943055513941239620228596154765326172137525433132572663070129799468249772340923817319355632563111324469963905938080781586253345837049459135727288798506095306247447828542735476802875245988122068082008629222945857579260942866325958973822040599978540826449191751590127621304591414078663766320009093313531177088131307168573575157182669236805674614443912344023955849797305119739947819429033312205645817991800823891687234976763415222223302744784814731441422746758697357951718687217702848996436690009609955176331718646833407125991079139810077307529965341738982919861688942639989162242507038046233457678083572656048859909790350237035970912456668641653683558362197930658268000948565014896760379377126208522670055616370531861861449512879738641015418126237750824385385691348309460289980043014741493359004026378217163238364636691203572465060043679925350196319641424569660437157434606965420812159445416648824440587292745088701885070318085875226396887783681883317297500536305487905468018473092357620216506637748011199992256816468692042110375236175499724844063863811545812776242899867957893400605594985161731325208576263518955473840932106164104156401858768224292938611390349419170357107549544139811690462699292560857887968709813387823852361303854491194091274544511957752129238763619001590077954404615879408570163513583701686579719923531704417861120218963522221905108087039920113217812483457405477233458794748718644510496483627316367164888779548742500954766794062425741404768695209551064410384147579638525182441447939513800390069035389590743406896625614133629655077311140649411161657120151940192251816354857039859429520920401557739077781788579521065440719954063566743057978006857599188749186233016240555323449832896559372589561357454660745137679187670129680038705861987043939501101850695577975487698400936455780157991629953629623605289430394342981263230086254994591650458373362321239833010717700632536317320684916641575066926021796580594638165858426414469497332)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962752094399687247816819125556738,769331914522646346385003965215352405080016033747867145,51629113479075678573284427107136218383597219682505566146827800,769331915280779126331242656765504788456838883997685273,6302367043769385108677550486531693331439378931279111427610,6302367044866180435254933784168918843320682711582319613467,51628990804598043992167219275565209448621890990535674573395485,6302367043769518983927473989825742946130933167255935292958,6302367047423986706545602136010499586319962839716761736735,3763492480381408751883483223589,51629113479081157821582205728700978419288109141893651734238876,26861594246142497986205,34535655962384952006302,31584104822205691008672,360275537912893099765470882,340930363831955191593768611,340930363327552033328273060,442483380261475680100226725,336094069753274360757032614,336094070185633119124133543,324003335781555780356019880,423138205676134613663028905,305885389230775280165754538,493256788495342665231177388,115168220845,4248692427096181505826641581743,105504937648,106578024115,106580186804,107654649525,484794307758040261008234167,109799380664,109798921914,109798987451,6302367045231065173748113132660572111557421593332512298685,6302367045231065173748113132660572111557944114249823721150,51628990834535078780286745556660326665435820326946701458052803,30255578934535570724548,34682797512225863112389,4863988760683452104,769331912827599145858499555090785891172025983596533451,1267804147680352996499180033741,37487135036140255418067,51628990708807206526021325495974415421689583555453934680446679,2416697142818690463010056738523,51628990768673967389828038305049246772809661249480939065874141,19554600181095744058267587171194592,25962752096817538851023880478267105,4576066273292424931,30831778316589461103425851427264233,27451007124446385706730,26861594155954623846124,2416739461273719753907621893873,287752387290192760381085426,264782796933714012697237241,2099788120866915185882015340282,696981374102783355927101626065837685741307,122302606976214152304122268360259016454,3109858921414632362678089488135,2297893588806168727225953851146,36455018197933184128781,27451889966313866499855,34831632655242214119185,25962752096817538851017280992876307,3783299521305176813237878626071,27156489916752268072731,227305653569578170133059356,290167581445112009000785693,422944692426040947061804561051300634569036940865583580198401775392,1862070986719092325309359888162,67797605706495997293460516603259197220,37192905966481298560806,3783299521305176784648696469287,2416720116099134423836301367080,3109856503120091105275994412843,2287990063768852693607158781741,301058541308287839143499567,307098446706524521676904242,28383405301005160711244682222976070924044446768995769882275083272280381237,102820190009,4143813095423579962,25962752060549764298589608973473595,51628990873447925026558575633586588405054929399316920302606145,6302367047789362115878327865561420794499429937786232543043,222466703393909317098968901,304676020545159103629891399,696982703330798934589699265315005591983947,276870726549892051369924429,257528946742000473762338642,85080895838114635599865756829499791189,3109856504005751019983640270680,25962752060549764298615998326019930,3070233959825051595825124317019,305894981537693609132595036,51628990708807206525955987958293346497586015516214315208447838,3763492480381156539303864473439,2060145022143431281212756727648,5709671412660369727223117164495756429138106214,422944693210810377437840123598306763666227093959672361221853845352,422944693210810377437840123596977454421961519708690351982252431209,3070244839271966386558696986474,2436557382677474330519436203883,2466271568626570575564973414254,25962128096456822802563102191654767,307102579966246302905309041,6302367044865511293112938488076928394922044207274006976371,6302367037557869301987232713319655017030993218825308378999,85080490189924980418096507144166086520,374785747035484401603123065,295005647204103770776639354,74445774203715786664649797383481399166,36749301299813494134656,257528356446190115056555905,3070196483124643542324197758851,24015373314535170207209913720805253,478752777568851908727478152,34388009943404070901641,2268149173217337386396398393227,253908023169185270478725872963636598669,33797822254624552359825,276871759909884328860096402,295005647150023189973276564,307093871986212386994329494,247857539806734889492551576,26861720371111921391515,3549205980934084508,51628990708807206525955987958131017890069973073454196973672349,27156868263103848159134,442483380261466868974720927,459410703171512495842432928,459410555597559907776632738,1109328479248702872074074789795,422944692965566191376033021079287355584277012484763774137100703652,7789386226204146541703005213366181,20608176124192823071773857920718758,15091123008167146522075523541243815,9087618921352024811390322480584616,170826001006506327374966314484598216617,70456386216586847059251190246918002602,696981374102783355927101626057038639699883,555392668548685893131951695983097139042220,93912587015087786359670213111188138705623453046767,696982703574187846202461666431055875577842,307104351141907755173976052,3109858921414632362678088964085,307094018911444295491033078,461847149182795861154797560,696982703574088819461061451322748981090297,3464762920353931254955829304334316035910508457772879352683295394797562,295005056854228226041059324,422944692180817711626637564929079241280113426696426667834105698301,2139382856949714265776266057727]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 26028045673940631516316834588105619093329911580474438766282802007552834686207373082736866059528325099570387675969873204466215970143302801128765779881537327261863492198417983467098833963569255569915903683907566117782529306024623212472690315308252800119063826624022227117804441168116487997929741516412250618896291808659804672991851609995066801004121729881359661107837270108765670954194743189303999586740025087741759580965272980787155892767896095385007521762344516488905861416694205615942644957175525960979276798794695859578383411877582676612537864831686010732344375460889186720936779340327941765455418109886302877677636587627043611455582528052211673697428462144555429640490501715071480910409136520606840920464587403543585764942567494629379812333865775994179405860374921243503807406340662250548423396545003702861217801354652494172619280346835175418815172779685332052781960443938627570869890641625559564732449249537360066515811025611760150950850750340151896756528800579929286920401778050738855238317917676678125151425212963870050542148764882709032046944285941921922272166815451639119917895183075459424892924458650447328600907690654412596893638426131951452096363196625183233834428423923235815789534495412212688988808831897442547939241932954874011893804954824760794974893118444096911105534377286366421304823753669234364248945160435337453765430629324391273830870331044885505243850642974757296606481444743688284626544088535897902887930404196982976574691091673909495331867542775335417561610528450875738667454901154159441246522898681145896518236504711395794215621937639446396006694210060954953894673083548672239523609160310118488263122411324994837334851417674066286990049133065805088915717667619976804658594970572754098881462334828994291476634948852533606394734613773371232975268273747907988196164519610947496571934156067633448676196483023204147058286941897781591533972755822254682471526091766492533061662705708333949082429989836988932427207982057364310631416387684920136359407825940951998103485395439316551832738933771195977843516062157678123769355211759322013727736824614950801633312690016175078163239931968388115901586267766594659341617714270332138162393303578534821498067614822247670813230384452548791030473652535669518064085531726074033754300614333841782427723110290395216137963259136501433376601835928132493077240021803042843422619537220492858416372148682533591427717096678889327144378719198521616097399712443556022463156982033964466234428580059789049091530645044380639293835774437574381291378765294444324864202002616880980455872236965059484383159879253162958793284502261827939228307768963424253711369662765966003578525785003821092413951567851529115796320983524984326623167949593402969818672165104913222227213579997946483670324388183389919084402546526686344153800246062813464621019127498673319048629998442571672042085957597317192695804728804312356775878520951066263479623508831365336124359756564219545790003245728531002437792027101745980922637418453318722251428129303314447995744238587681401232815110070041713557223996560977219583194330372577804191340853229147283950849225105543135626163015832887039129763678668270812896137604396816508908138335617742299007298786024388292450073923316219021739497851604723753895086682658080991844577897567615878958399098511823504396537892374603842497159425122473437408350771361420707241259092376089559059474833288521855760308517993667474998816047051053459276866041258896703887375649845400568669868381632888391057489799925924624375633627989252659203015809930382029902099932272107281498419256982648270689694445059076551258156075204835355775346920660419124)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3070244840157428127491186432001,307094610036051128199583748,220049883060762597666363397,10385851542738602978499239236573218,422944692916493396935515176522035535829093162952621289620255316004,374785747035486605189781543,461828554846755158048348201,253901135869125508853241904,285340734711847580704872497,379621450331966117467985971,276871169560024181851691060,33059411971728812841019,422944692818335857357642804605849604277139191290365494470817126460,227305653569578170133157956,696982703330798950301011905231397888137291,10304424798714567805537474441615436,94229993553,3763492480380958365525756188799,295005499630151179220687029,3464762926782811492398497791777593880909664139349165640776424076122298,31073919280669985137337926851467452,25962752060549764298607201159256253,2416697142818690463012472658112,3070244840157428127488770414785,307093872184388361979369667,3109815400085126236027799541956,3109815400085126236027799640261,45749042318667342387399,3783299521305122741461758974153,295010370147117773816502476,1109328481019049873395005069520,28042221911050895464658,28383337807336295833341671917092638529083845447506555904827290222797658325,82161009879770761529285684134358319185998666812639754361903318,422944691886548635860408424095700495586379011125759352792369371351,51628990708807206525928762706994689383287506144528485665970392,79549735557849902331529995734304038952448518576048402085484762,20852822964242673891791795947837673,232516303317698935466734976350303972121270641733994175576575508378131429005547,56377825827973983312108,18093989320935847619412965905242351,1383065732876925170937444827495326632319216,232516303978309788116673900329771643911267658596583156515336708027652475492593,85080896283817785163665322033730820338,2466273990020326920764349257971,162184315222353895374032518914072779004,3070215825937757376390993778947,374784271350003903954622733,301049243086313020036258074,304676167236186240122657051,28558900523671824005078462306883868,30992789678531565876379096182626593,4107749086650341669,51628990708807206525972324835137800282952186173977193547602214,37487135018548069374248,22716853391916786698027702912457001,2248670961509706490331322045985120718821686,301054999191141112865397048,422944693161728609377670633163194334855916738116073655863063386425,1257898205234768078945442568506,10385802025136883935279261779663163,3464762915934606424968465810191956524822912229364492811767193540892988,8276074915343749669611879468177725,422944692965566186990546832741700287674871619419968435996708870462,3464762915934606424968465810191972476694805344012804986815850343602495,10385831735697826784416854743259456,85080734083956028926590880087207614786,84416120105873029470470410794578516291,85080896432375420562882314982115383620,85080895838114635157125884663571355973,257528356446190115056687430,2248712171553710565360928662068665895328071,6302367045962395947901673156339488305012266739729272445257,4090226434055945436083524835659,10385623761771669292130675460708685,10385623761771374396451268792031567,7850815194895731525790035860021832720237730129,2466237717670549623838492694867,3763488853160777663870545041754,28383337892914384251920837148332223111255002397914017189600632581697870171,93912587015087786359828676694199542339969400215906,10884026937243897532069148304969246812118620517,2268149173217337386396398950758,11463966107086838174090522031710536336195492199,206047540632656924623975972156086720874,6302367040115586370297106942668669617157579096669214251371,10385831787687245000189298854500719,2248670961509864946656350574660313175955831,36749859820935689574778,85080895838114635157125884663303543164,3464762915934606424968465810191972476694745922892837876066901754517886,51628990828550594727753239315678753456665178562223767580612992,301058983813968420764686721,276871759909884330202274179,162184396035038551722396357649654651272,220049883060769193393953162,1001911596980225380468667250389038479317396,2074519502297913808192951903103863506016668,336095397918854265183115678,575683852261477400477705210525299906833126657762142913103976861283389896439133179676956938039884103588291,3464762926380929804878356138773482872825349032592090201663574008699337,51026266438358748512622066461608785387849879933412223120349652,51628990843502851221170265723235916505119147962463380974115316,24339961226686310358480019850041847,1372167394649112762597458120581828032469496,70455412472758985807693058785398692345,224887062078755809369823738,26860891458071701002747,295005499630151179220851197,1355807253556017969157626550835825901607423]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1222791512691994510245900561767525887217505406836219259997336007789921966565998188182530929907868616541806186604470009490313382881272228410773479504287013181020490368593581113376749048743034322115869486807802743663969431994475067374867264002173345446758868477316235119444857401922319622853288236461659403687491882382497390550924955828957861669782426808943122391466094176276489021464439276674363380584372548397441112657157836189013276888244108713354374165427231488239028345031016654050579656635056688613026161643252543128325955164486475650422430309634748995248053216017684708727282723482112833167290435399354975724845724797220164327152332665667297507062864740182112765357241093732206566278113489371121692870915622631694217158731157347958631836828474435822517473967423693850484757718781632667957565006252639552183159127141451591514802853651599086666549012638110433788464022075358152203166090493718544838683859512796045603491645538987929331033046043156924490793658781916286345808094859885006629053752762389525434619274146135908036919480806422149655227662828178316253855962839615254933905415147741157776908582440139455623402857059937899751578534367316736381452475590109717686383187838018202436823831859067890888360262701859077780277816551614221567484472821650903953015745210668986173534083992782247743574950307029166839501126699951873158823527152342384405576359887428655449245101642241337393132873482893880835013634717859513311877639411304998934311671884758013291450673448191368309612454252235327236719270219595917879607753047451992499169102885153010712627890233870490592986570119733177439551206462714528167790008855015524461648018478599843498189893888560748739244355326957872442766575799719255609651627598698998127337354878761212289613783332652339701473800924022951663940799483976355021609529623503024432604435752718333685593111824634674188204562272983247287340323172860128899034735111456370923465151808711608951105524259564511396559967174786007916097090529072770523851833917484094208129877224998444242941185167816097785285615712457681785467442452689146376284244919930594288653407206326239216322919846506468475168458283403904993988728961003904535924406641483350638314108334664139212881818802825311250285162008345451307875576749856260817831036087958841309835575979641497408245072208849910589229490347350156813185856210732560984333981373446292925740843683964890541582538343474102529603472505809644874819121828623908248743030059930338610475156825355346330756645036456838945689384852830978787905126457362548187694411369810039484029226007381432041485102425891851802344047609372992173767745462237955953568283639571678736459819432536380601627573703122049379537260552908219128129560986852946613125581552360989826031609058359123767371433809386247625374872338090037651920029356855693980806288031984814981241051730279946058172452378064248050018985587347028825435825793705956167778128573579922589551650594555597490742500200020319734209308667649580820208872158711228840365982025550286176353140674892109396459542547175469352132769384611627844992451567904825716154351508241226486941335265967853892490506957370701772905893488310564594692567513103868318983591358657080441485782581731674035205358648146036274574465585020802193427791718583750865495575601644390698270772115399158178823075482885194916720917924099938320924135099826769119564903251346889503454770429872222099970671015061860593224827247415903831521233154416775642126771254488541182308988948206681998598)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [295005499630151179220654596,3464764572889749846960038477591160974850059507438532426283018098088457,51628990828544747784529059893444553252253754499773661929839132,28383337892914384766863284852892356401539305381819197576421393825021598356,1904776276950640057112499845923437741733186078372984898268657019792051505934408350,290169057184637907912399520,222469064559145150310488741,162181069680249471591476993420529703591,20852783340490156893750692578368168,93912587015087786359690024991356906015868513983146,46773717306586240691852218624334817233959721376439,443689057994795513178299075,76738991254134389039796247067680256345210323833075318873889480,301058836564314606005328585,3060849019024059376371295059777828513945565353624658915496675323336734759122115280,2297547566771671016139115126600557825332126449899197967595478827481417181939112663,25152703707364657795374641096366810,14929646208587667054961133485562587,84416119897888222538150001747999333092,51628990708808668072298256427207016779014458725607065060154098,301049243176385011509762804,25475944480814817207829395441785593,85080734143383199721626390246577937147,2476164204180808097878546815740,19797890041791246993900453969009405,28383337807336295833341671917672512366042214302210994888373699188140317439,422944692818362798678914570909512901615204027615233528150371900163,36749283285416058592005,227305653569562776970369798,85080896402675740247755807804422822666,51628990819557608395140763611285200364160113452814341611232054,1383065732876925170937444827495328780327735,3464762920956533021552950657662555808465820703710144231860390564502329,28383378341052065023757197903955668424740857758608412544637330255337626427,284086703297816961370299378606359153028301531000882750232651130345188550187842,257528799168047884085926723,212686865177167964631703080961911331658,93912587015087786359690024991356906015865024322475,11463938844615208295858180311154013999909280694,93912765731393539457897476396586156840002333744057,20608195903425058553630601795607483,769331914477908736394953076527576618565920199017798588,769331912827599145859392060346346109820499366459513789,769331912827599145859067462559686514071868306667903934,275659882268902548737268671,34535655960183508999104,769331912827599145859067521985647054527631812052949953,6302367047789540603507684171571784311455120488175712377794,93912587015092438739022788058432977964747256536003,6302367029883692202884127929181878530548687896749981080516,93912765731393539457897476396586156840002333744069,3464762915934606424968465810191972476694805352478827625100987575966662,81960142624238387744842938872815673905420288384777017672113095,79750602813382276115972740995846575326952259268325677523573704,10029420151339204288242881364057412010009602882402313706441,37192905966481294400458,51629064439206677022879741029350965548932165810454834185542603,307094609207254655270558668,769331912827610035560721004697608985418342277473147853,51629113479063984731323208496455834358826336758011923413638094,422944693161629827211639066386666416429347421473833422896141474767,93912587015087786359739542592928321226860989291472,151546921036939606610116493107076176849,3464762915934606424968465810191978459843616854306812613664324843772882,28383337807336295833341671917092660301837361590359221580253075379665148883,290158726161244713024527316,2515648913992262608798473722839,37930991895585999002596,769333742246930726892418735737822434813387264305896447]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5226524096215951883410345222953008482432995931893133792345401216480903462023265710694454517934272322542814020835205769554896820588624392923794174402776923687902474894245962994253195518379454787107702863798720220615972059775308407327449875904050784616749093029377409121877972374797476446119536297322092768807999238792380176549843475844569894624523634782852548095986454644379628143181446294227075359343841426521732968557306791174763952837574259587020471234844451018582232083882739020735151251730096865153780013897275914528509643274601437621494233326528416947999223661409096691624598409076098586112122673963723638857533780343400639746416752010385534891095002691669763071068905011686172619730719989860543464516136273165791099166964293959922064821788899653961280605216999465979785737471368375627853363766021078289984026348543302509288798707249571832852987946687057276783581498812193646053133651475341268902553148327430423409794466361091475519729294348944281426203383944231542543081963731095747348764014161192263822524735682903078266765732593373685474819352786914348099322077517322696412487284850852101849122048009448145926625503227523573057783049310180452419043633991435320721111459304047720537091772472703369073575852099986884199753273773564037914044294494916235787480344028330171473181020681031554188634751676305573959618189627405560789560383321830247100628629874943380711031652577205711306210845513409783911807725782685506993410275319809752931378285885788744679483139836014275454888052266967886694225956742566981100759913988969274811883277360723312555017085325193556523750395122685826981302338835534046599468971436735305614941038512847976338500482477911557324911687307959098985438480466392339483840032434838126043636602785599133734903120667131466557912039631617239958031783940363619613045072503826154947310064867724389896938180876312807095782461609830454069324831990554721728462968776059447143769583509622246090703280306373431447750173618846345845331587507061385040459390931254930557974318913260816247502680314057217361240446813087076920564447556766458626934041271713288104067675586031559572671591623157618465151724168274327139523030224918267153061319808264966359341437479904906440807194286892208793215682944274510375675072546722049724417624734659678456254032801959062741896386553219237612153348562370858184719691349649749087026167635936015394220264771346535338806082162802615666439212002002894653190332223498968088982295693658633906321179964067262997305764759013865737272068567906877121507322636089068685191796449445109305823389808045509579406233084368564581892209912848856180447422931814840670108613744713573665327371856083987414926832968144325015006436066807084174614479112922213569595851212592884030282605203953844175322225293635612334192717634428609106127576316152156878257363374665308073051016237421611376415379383932627786573962385961661037270191162594508371019743572117029625935026493678280544338747865300073183077892235728614416105912789970548894185497334993577688412030168940988788783507167132478238545550246762798692147602936194094533240643240246213697551908408943037246396116851527719960492079118980408976346792)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2466273990020272877568820812923,696969406425897053925368457537443566361725,19797454239743702809986264134229119,769333742246985207964825677562044042786113197935205537,93912810332883936519143759468022954441664208608424,422944691886548635860408424095699765221526601915395420965241494697,10004900222685350066509147811623007068532750033773831429290,9735181007492953627438078734844552652215851948269517446315,9833260722108370514373012944582172439967451252089267985581,9710661078839099405704345182410161004937527249752397487278,422944691886548635860408424095697331124379681834256301676944301231,422944691886548635860408424095699765221518135892757135828009131184,3464762915934606424968465810273646892924169327824925835418854980099250,422944691886548635860408424095700495586379010535391484839625792691,280462349459432497087294326977607156412613092028710682149156858540308508187829,10480949485119482045774714585087254950388398020393563273156125005689923985625146104301972485872823,35421009621313155243193,30830530399284500837718460707806394,5709551623295813058546935834961247533507157181,85080895838114635157125880259350731967,2080011867345974132076659447647800379874497,28383337807336295833341671917806398514307109821128909685002960661137104066,23041896886558697577210145881332931,162184314865784846490311425783475117255,276876334648336228391525577,85859938357287872930096615714726176479865553630150752784560954821123214442584752322977090477189143757,208713946784002256839533280177427553487,34805288373654612761776108930768080,3109834742898240070094595464402,301050276248127121098677482,6302367037191646409891117632640778218001385886048194960624,93912587194763522315271974140904378704250155605233,28383337807336295833341671917806398514307109821128908651985292533402213618,4576211425201855733,190000547406407234614662866745722016470079404412205789671784554654864035985091337909476608,270826244899466171747704066,261155133904987820138929413,270826244899602522196090118,18174841636598119316138098999729415,3464762926379948920927042837589443316413443991123341857270434989645098,373638796267585373092199103976785707268745770706135121520590249421956319026475,769331915281002351563942792419298017590461379474922994,127827189572650652902866076073658659245265161950941830802387289040000074216022552968437237,3783299521305050683868794789366,28383405301009580036143512525193176315343588825428841690910301141553421821,295005056854219429948038655]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1087333731210971764721733474588546654082581192419493574978802961927139695275835959755126858385903986917067823504596113279779873735304908322479715928438661618947820756776670040328618851519947018908269678248395573564594603250288817877304342578866663691474641235971817601337986174223107794306491468552636057847046344741351955442325356790527314638191190144217305808672808608191739022734412132249393380647661337762748244602030875916870719585734980532300381150796854439336895190789616071609147623272064575846460843333422414277284490812898524023972516227128000110456360452168734494555941101827013448382357997202019053741527344826168035243880034195919183375960105439416888465471684912022676614990580633174490398911081529239397745683543968470768319527415232061045329863452153429564628199849436897187810548621469162968822624772381550464085651163059994112419000406664154242571583600916647973610073380007618427442565537060047799205627157304512856567885488707748433793933762502877599499208970373601602595601143095475108008796287066359343246613863788153919549972757678069621852058185783216446942180099257299519561020418067676186232587000792163484366611073886301081755631891127977385775216230139203266078238910850800321656222390631875540940415701556926174480638909642248186352237177812209792871666738088184402677078467499909290391213620704282849649248690423306474954638064860547484173011984420610582786972649835159995417585270164210010070383768883675430794189296017124999076896642146295410019215528639035619043056168812885245628332276300613374598371525883868857633726377762944340844321935938675816078629171442121333101822697630575006690578283698804771613929947614519447436609790604551654495627986997124152758187533116683670074290513736550874451118247957476093878731117427884596638775725291555261166202198284769823182043101752886147985937651807769087061869124966141518787413785595865397108691030103870723804492248399372711109832766385963522428440470145116277314197822322062138325421330646298173139270712621127824567458735145258287567041523661961233374774877935842188533271288185788984895196002331701592312185947092458936404860565141232103225596845992669894695812946676366615154266093043266870292987527477004815095995202479915992941958851614886315701287193807351985714319023882911535991080841051805223300697526568967499499280834721244320286427205087927883406891423856293052487115512311564759508249555997308521200826235478735503783974644573027697276888927882400839471190584071935324648679977763547356802466717999045561671678900237419955291249515368371354319267985018446602743059915896655275548568187445363537645509764066996926382890936245525668088455239128342858765204973593609975216298076298134942770515129886257322053303319474019455383082424501460942648999390386054887304814942386893329104301434722678629452228059063802502546575838458874752179300372319413463758877102964046462417271031777316462782576019175507890747313442787159672646823127775635332614640843725719019211982399803598615515578825734885288)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [19797939515866470812043629432544768,33426678756007510029065091068239387,1904776276950640057112499845923435549257684499132290550113417706489721157413772836,92084595040054586729189921534781527564351666396717,6302367037191646409891117632640778218001385886047926525486,769331915013268185270548409366314876463146150701342469,769331915013126621159688130962055442613636182765248283,6302367047787533280540165168821346306903002239021767499569,6302367047787533280540165168940193389034134451332524056388,422944693088174801687172665915752973292820869006924980766488436731,36749175161640532418557,422944693161695676629410658438249600510008819053625421896212586495]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 426417341581306876499629070458793554399641912222970519132531944745574880926022453273516414487758470259641983449005071674382170593867511018078848661871032642909356837023459899485729119916337062090506718713230191617381553608660206911683374824430435617101816796808919619022115970202325334876924191574253837753815041526728567174451966796393526900666909621160899645852713373102712963169991808182363839331950038679685934075994355557218311982573709514140043116015549952564160829568883175479523692639558897648570190730749778697296209302858659578483687989042470580232403463749664232444437748309221597425164043673356910875086514206719660196509614045595258603753828640759874504532243501120910681190568139724261501745435244567309560853780584904611935293447467091839944319005474487786587542487578968989207404864439780838626694860542254150800988167485206130199190165447404238461869642322875836252337334198938525744415277341051618716879699576629902641181893829484557454164108446758509237825486856840804275017840417207017870971308486619113105352972816298049020490400975772200957451919486441082495561362876026754615685165137467657616123073990053619904690352137601041456823885783761905405490293441528791810301254467276023752632801224769568374709526473945449631800631815944072298914983764188601290419278700478064234851617934234201331895125114042006752605229300715524386316247395250467027997264947863790951109025799655950780215728573237069384320809786281076458596016043513611519359755196648971421203168480899215327302174913985822769251470432338943253854916105699811935180117427047787160120563731998040434319984467500338121845628702478716581044864440349558878882958611321949329633995510489554527589103942476458839063543867718632404802229676399245080123839232895336710451381182018570670156356498183172280839006967709735513196527124714282237547967217950945668944862703526139880236341367889304374637950329828452683838854964391729730681538700264265095929366775723693484865813893556279656335068286517032754113637108004063401000295382960989168996941671486329105749673749951435147802750540105144158293766415056800193886448784630388062011099146480655597502898710922219647450888428596910382252805536539880038120193503030071603217771079519994552236059052520885642864246374543880947608235206571599802714836352034179250885916657051422468008583070312414201750314802113248511325910805879532862621830987392444607879142850775928357350468068280953303682073589004618152272519915534406901336817448340435595266861831438139458317985088031780551324882175421107968498202334380507684439443889555226916683920903141862811243681663676909072961601643890799274716352796736861179178382937067403610980320087990470243819568761215023147926700183850441394983571486293734945199235755059456144916931501471043728363855521639980424281457325006373)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93912587281875808247032242548783813469226424115347,3070215825937757376390993584277,37487819466751489384601,36750202129710532731034,301058836402119036642304155,284125610047548080298369180,3109856504005696967994166812829,10385851542738602906428448911433886,51628990708807206525928762708211772635391063712921281575035039,85079273245348761317871070309357363360,696966750890602179998405235261374360330401,3464762915934606424968465810273655533798825475303738118258251751792802,3070244840157428127490381029540,154185807192010989274821678819566420761591503355357712523417354385492880330959131761746086,2193797854815035705039595474980928549267176835726520603693025183633946694243655854,2080014540567569833150925644613477519564975,769331912827599145858824073644444612848555935365636304,93912587015087786359719735552300421778567184294098,422944692916493396935515176522035698118084180033956676265592529107,769331914522630018149115049625450846122922669818290390,3464762915934606424969196739639842032227365824504914084588991429255393,206050785818193509776291195886045438179,769331914477908736394953076527576619178513108070342885,190000547799181244607744203541344167754109024546644951000097109346015575149010874346545385,93912587314548233194731769624695408698781586465042,170826406852794190298802348745090343188,232516303317698935466784028189733567933122933944656687195534850635415304315211,769331915280735563542055450201740590683008022101664212,253907698650631608804507435111357587926,769331915280735563542055450201740590899284159919071710,769331915280915239278011032153308580577124780017492450,769331915280735563542055450201740590683008020759486949,422944693235282400988974189990748202826959587291482232561536901606,422944693235270428367561175234042278240809975500913153568106914279,422944693235174643742369034142084152324279811184786103247974998510,19308966300216695597706226639941824415714916305251205645007066381266553368260819977490619648934939220765945571514541805212226764007154175]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1724569295295407413683156805128398797236139874631922333435233517775895127694722014869334914623257044029536372283002939293327593801882550230642646442671803030413879171128668914316349091733791385790444743118615024229428098618618890009270064222548831473155950524887915422215805134873269868972628315080699486170496157197114604091676531355531245416490208006877499712070422007597776986821795661535265540506729648437956423838445064333404620525774155280896817612742693322504567864845648158887672723800016579457295572687696846899185234804324071685916188096723125911734151702697077003725009631641379968017806164190098608147330609177998697543957919702276787049659827466584591688513884899368450424850954594197874628255103631341051704547610177763184233182926007453790245493767278203138391423780908095326039400837953118297741705077826032255493471380061076534530646788930362655734498052126076512946872230454890440569794162632022871621724029013118534579903206690283113526231113110852704519115000616493938405715265768354206294438174929741934969798541449997468994711017308816316771380905951455904665704025041852947339477022109584843349530802760339431262946754092115968506806781639551964609247084327163381229006455663152764857605290606173188509639866635948089167023082669779096424809249071669355056657961123034786780646330356441628117216505410453189638632132476446760351455248023378843007777246023559720598380853316439276047715828179360784494272405753526793830894261665170111393418040407665754733060298700799635371668545450659539206367920757244161007869507627862850033954043856679798248842069084057814019841005359536728500248661546310458989126316951534758577242201176214733058900815724220126168619391577281748757985509718484489640651227974560297046728146575494929642163575735553004423276385937107669245157881235960844296867357828806508077080769839745334691911381889604776613462513088928964417027843010737622390831357919427846775272524269122904905035023855773417883891490145212857413252621838586438432083028132630327336025524296839080224357450437144650444499318274011668320248368985838648939364626784818933614591766217125790400176911846342019531322169283582801677766948692317524110514305598426425952470420995983217524696427671860657467988752941237794564223599084138087940629241004839510263026845332552446472706232768994740348608554126011977495478837039741570016564664532653773325728889188188118504725452540755988094756174248462016860061635608217873541757959720070920179596977072414954452305260313432611858587091888124286874723678043388372071139932152390834125083819701708333279218830959474019940072989863169731898445595936317412091267500780728293075170776008395646161630014186501740226642515003512129527862429077584588193964569618136728601063559232468837243537848079721708274377885930484687600447623657972031077527775214697528873938992525161105513852783136861513888483125197504508061656429651586688537536507108763357388774644784160049775064874102466642579804897560464746268433798948557679226245540002608988676)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3109815400085126236027799708248,3763492480381408793662777598686,11463971549606241892137456364680083915215774433,11463938844615208295858180311154014000715703010,769331912827599145858499555090783086708377065414927143,11463960660570500422106625536692646098633007913,11463938866548281532625973405872085742103339818,93912587015087786359670213110745416847852813198124,93912587015090444897029110684623622254160594117439,93912587015087786359680121471042622973665025663811,769331914477908736394952997294572349644347200825664374,769331912827599145858418385803226454817583857367196621,232516303803047088877006876200582648304539660164017273308156138587375610930175]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1873696423128060544131424102095038458486107002395299141409616897343037727118557668341858927584176337013433094695780518516133374799073778452224435105086592810973358198315226734843148822685256582167347063565622073674290116963159498902966776677648852322144834012560566718738021871250295944925996204317665970983149344600677201192953356762378866099486733598072950113408286788711429456307659193826336635414525242226886977749150498332701882743534127317388752935684931466390723969202573653491739716180204426227067697678882352603856188630757477641106631048312859191323116897244410126633086469434524835307448617837712699869657070141794696575069305278609634513758882552377331129621889333423715907686001009684095063011046143480833764386378803780908501952704366328314349911886789974944512857454546379091919233530799209443664127314938663511454627263425529715987793121839809067040975408915314177076662400037175626424591811032465591305450922892162266082123056345703089467927490499271153689636088925514145699299552479393477587484112861923133560000963868757712044523998830305443235631991720267419454618025075911952837882154298457921479064508257297767931953159707301821253322542282482154395022311822996741280387507035869670424692069737202454128450596018581890089440644545068442819172124041019064372666734531591947138145750314260373590424963772108366197551176621883989328502130178783775335786959902862118590954788991506283320273970214136673164176999182887484078831964377557942230700210829589066858534184076582957599235968821047926305013904221374194514174040127294780242380082996024525255897553997691277044478870984759773786430589544303193549139190644883927714069374888424812991457384450955334670326049844401263114775383683184480300386401801633990257136305675294104944533262344557776686342947324041007820328071516567666880655500258549785256489736202438464710250455856083660590971883906863111951811282730421754862017246196532395364273247618953767448073857049002004197725050479881455594313499646238192297966834236229873505533029508304082283706856147372120988075334529720156423217343640700125968824810279559832742265103087323582805928588220423076106598464746108494940280655380873981132666168382890117591793624464448872539121382664766011529628686379858768137222986164536966761024805548092645446994275308462327413765781982194565013509508273838328885590174198541709430811745317713670593132364187681047908010428987999605612401654734316456511303541692310134475098465435309073071016185241910460529154879083992581866513450666984349059418946710696991395891860055210416136602223321160606363049246663324386755653866738287455034596997313118974381834488652170395903864637184207953140557190517199644245084026295277083561884588711987367039869735161655972056896208271125542154863837692852731956293566038743308233666683950383319925888298575615945973581427029996729479589064042410131040383887806203336489334349318875245829669256354165279962401841938926296356994128460099377889682819836332369621157252)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1399406597243067418928000526263917724607572]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 85 s10 9216 (Replay.Compact.unpack 85 9216 1110122066821653953100310148234890410486897682495728560796020912660405005498314872374619292431181046961709794371619815289107869093396039186720294988342104291010364849030640245512952486036634807455528500741425487625056695932448536169201279337814677666054524415249482783244545840355997680388383257487835295206657277737617043466894925790419708137032722327347878341206752569987302405338564518158171474334011135825776741655530651822021968798425840025478512525876)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804171798923630174915046582171769837596327972798683387151629476041850880 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 9300
  rw [show get s11 9300 = 232488804171798923630174915046582171769837596327972798683387151629476041850880 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have bit8 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (232488804171798923630174915046582171769837596327972798683387151629476041850880 : Nat).testBit i → i=41 ∨ i=65 ∨ i=112 ∨ i=153 ∨ i=157 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804171798923630174915046582171769837596327972798683387151629476041850880 : Nat) < 2^k := lt_of_lt_of_le (show (232488804171798923630174915046582171769837596327972798683387151629476041850880 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804171798923630174915046582171769837596327972798683387151629476041850880 : Nat).testBit i.val → i.val=41 ∨ i.val=65 ∨ i.val=112 ∨ i.val=153 ∨ i.val=157 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
