import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 39033266823171)))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432581) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (.fork (leaf 7379454317793767399558) (leaf 41232558546947))))) (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (.fork (leaf 42334217707533) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 112709673787525) (leaf 112710479126669))) (.fork (.fork (leaf 112710479093893) (leaf 1171471)) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857)))) (.fork (.fork (leaf 18143082831885) (leaf 26940249612301)) (.fork (leaf 44532435656717) (.fork (leaf 82209907429036952849055752) (leaf 97316511015049)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46732801122323)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657363) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117108525670533)))) (.fork (.fork (leaf 7822230218758660702340) (leaf 17044108140563)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 31337759301653) (.fork (leaf 31338296188949) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 119307280507029) (leaf 119307817394327)))) (.fork (.fork (leaf 119307280507017) (leaf 119309428072601)) (.fork (leaf 119309428007049) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 8043618172539877081226) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280076)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103914654638229) (leaf 121508719763613)) (.fork (leaf 103914386137229) (leaf 121508719730829))) (.fork (.fork (leaf 8117288054694580748428) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 52231030448159)) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 122606352326811) (leaf 122606352326807)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 35736342749213))))) (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53328528793617)))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 87045020344130017658339344)) (.fork (leaf 87046200935750735069642768) (leaf 87046201075363972919820312))) (.fork (.fork (leaf 87046201075363972919820304) (leaf 87046201075363972785569808)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 106113677910173))))) (.fork (.fork (.fork (leaf 123705863954589) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 106113677910161)))) (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893785) (leaf 123705863938201)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 21442960056323))))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 54428443107331)) (.fork (leaf 87650737709102135901454371) (.fork (leaf 91820295217283) (leaf 94019318472835)))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412526040113757855876))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628003266595) (.fork (leaf 56628540203047) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 100617059360931) (leaf 127005338427555)) (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 26941055131685) (.fork (leaf 26941055131661) (leaf 59926672416811)))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 59926403964941) (.fork (leaf 33538393350181) (leaf 59926672416805)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59926672416781) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 1433647) (leaf 61026184060971))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)))) (.fork (.fork (leaf 97318524477583) (leaf 131403519221927)) (.fork (leaf 131403384938639) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416622097) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 62126769446929) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607889) (leaf 7084346957107568115856)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992)) (.fork (leaf 8855301943827363070096) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 1482805))) (.fork (.fork (leaf 29140480991253) (leaf 31339638464533)) (.fork (leaf 64325255864341) (.fork (leaf 33538661720085) (leaf 64324987297813)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 1499191)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015777091751) (leaf 135802505339063))))) (.fork (.fork (.fork (leaf 101717107859607) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 94300641436780481776779288) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (.fork (leaf 136902151184537) (leaf 9150449853405299277976))))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 1548349)) (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 68723839311931)))))) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 106115557073053)) (.fork (leaf 139101174472861) (.fork (leaf 9298023808194401697964) (leaf 1564735)))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (.fork (leaf 35738356146207) (leaf 69823350956079)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 96114251527134608588390430) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015642808479)))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 1581121) (leaf 35738356162593)))))) (.fork (.fork (.fork (.fork (leaf 70922862583841) (leaf 35737953509409)) (.fork (leaf 70922862469153) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228420168508112928) (leaf 106115691421873))))) (.fork (.fork (.fork (leaf 106115557171377) (leaf 9445602264933327044768)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (.fork (leaf 6912925767) (leaf 5839052807)))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 15503909063)))))) (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (.fork (leaf 57729796874311) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 6107553867) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 14698537163) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 51132727140427) (leaf 44535388921869)))))) (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 59928551710733) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595))))) (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 122609439695047) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (leaf 132506252353737) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))))) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 102157552558725185994768402))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237829) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 122610110881991) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))))) (.fork (.fork (.fork (leaf 9150562459341049888920) (leaf 1794139)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 50033349713947)))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 138003542139083) (.fork (leaf 122610245066955) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (.fork (leaf 53332555816989) (leaf 68725718605909)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 105180088500219139439820828)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 123709890978005) (leaf 139103322218715)))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 139103322218709)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195735) (leaf 140202833862875)))))) (.fork (.fork (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690018385) (leaf 53332690018337)) (.fork (leaf 70925010280481) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121))) (.fork (.fork (leaf 123710025179345) (leaf 123710025179297)) (.fork (leaf 123709890961617) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))))) (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 1859683) (leaf 63228831637603)))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 106993846205060452603936802) (.fork (leaf 133606166798563) (leaf 133606435234019)))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606166782115)) (.fork (leaf 1876069) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 65428391780423) (leaf 61029808136231)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 127008828350631) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751456828358694338600)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))))) (.fork (.fork (.fork (leaf 1925227) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (leaf 130307900137643) (leaf 138004750229707)) (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 139104127639781)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 131407411994799) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129856716849)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107241) (leaf 132507192107217)))))) (.fork (.fork (.fork (.fork (leaf 132507192107185) (leaf 132507192074449)) (.fork (leaf 132507057856721) (leaf 132507057856689))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))) (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775))))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440295513)) (.fork (leaf 66528440164409) (leaf 66527500640313))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775325369)) (.fork (leaf 136905641238745) (.fork (leaf 136904835801273) (leaf 9445854497302812360920)))) (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))))) (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 2089087) (.fork (leaf 70927023792239) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 116061638510494949099438144))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3318163)))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3211529))) (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3195149) (.fork (leaf 3244301) (leaf 3162383))))) (.fork (.fork (.fork (leaf 3211535) (leaf 3326223)) (.fork (leaf 3457297) (.fork (leaf 3178773) (leaf 3227925)))) (.fork (.fork (leaf 3277077) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3162395) (leaf 3244315)))))) (.fork (.fork (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3391773) (leaf 3359007))) (.fork (.fork (leaf 3490079) (leaf 3178785)) (.fork (leaf 3211553) (.fork (leaf 3293473) (leaf 3359011))))) (.fork (.fork (.fork (leaf 3309863) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3375413)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3178809) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3162431)))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))))) (.fork (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3457357) (leaf 3178833)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211601) (leaf 3162451)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3490135)) (.fork (leaf 3178841) (.fork (leaf 3227993) (leaf 3178845))))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3293535) (.fork (leaf 3318163) (leaf 3342687)))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3162467)))))) (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3309929))) (.fork (.fork (leaf 3457387) (leaf 3162479)) (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3408241) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3359091) (leaf 3424627)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3539327) (.fork (leaf 3309953) (leaf 67)))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 9663807495)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11678048302))))) (.fork (.fork (.fork (leaf 12886007872) (leaf 647175)) (.fork (leaf 1695751) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 10201686040) (.fork (leaf 10604339230) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12886040640) (.fork (leaf 14228217940) (leaf 15033524320)))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540)))))) (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 105562780467216)) (.fork (leaf 9664323600) (.fork (leaf 116557896908816) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 86871619387416) (leaf 92369177608216)))) (.fork (.fork (leaf 95667712540696) (leaf 105563317338136)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 92369580261406) (.fork (leaf 95668115193886) (leaf 105563719991326))))) (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166)))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 95668786282536) (leaf 105564391079976)))))) (.fork (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 139649252048936))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677589550)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 116561118134336) (leaf 123158187999296)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 139650862661696) (leaf 14227767375)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩,⟨⟨(m.upC 7 0 [6, 5, 15] (by decide)),(m.upC 7 0 [5, 15, 23] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 27] (by decide)),⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 0, 48] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 50] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [23, 5, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 0 [27, 9, 57] (by decide)),⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.upC 25 0 [17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 13, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [23, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [38, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 39] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩,⟨(m.upC 59 0 [58, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 53, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.upC 62 0 [63, 58, 54] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 1 (by decide))⟩⟩,⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),⟨(m.bitC 5 2 (by decide)),(m.bitC 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 12 0 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 15 1 (by decide)),⟨(m.bitC 15 4 (by decide)),(m.bitC 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.bitC 30 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 3 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 40 0 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 4 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 54 0 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.bitC 63 4 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46182978195469,81367350284302,151736094461967,81369497767952,151738241945617,310099059052562,327691245096979,362875617185812,433244361363477,362878838411286,433247582588951,433251877556248,50583172648986,59379265671195,340888606314524,340889143185437,393665701318686,393666775060511,464035519238176,85771840229409,94567933251618,217713772433443,367281180872740,376077273894949,376077810765862,499223113076775,499224186818600,19596021801,27651706922,23354118187,27649085484,57720213550,62015180847,62015639600,57718050865,62013018162,178140481753140,195732667797557,230917039886390,230919187501111,230921334984760,230917037920313,459649822396474,477242008440891,512426380529724,442056560644157,477244156055614,512428528144447,459649820430400,512430675628097,477242006474818,512426378563651,24430219333,398961164933269543421546567,58794086472,63089053769,55033827402,58794152011,63089512524,63086891085,34536232497912903700559,178141555494992,204530908565585,178141553659986,204529834561619,169343313154132,239718501879893,204529832726614,239714204815447,459650896138328,486040249208921,521224621297754,459650894303323,486039175204956,521223547293789,450852653797470,521227842523231,521223545458784,21745864802,25503961188,29798928486,21206896744,59867893866,55570829420,408630210234900743977504877,32174977212080062009454,208931102888047,490440443531376,477245765030001,490439906529394,472846644777075,490439904563316,543216462696565,204533591281782,208931637792887,200133397287032,490441517404281,486042933760122,552014168559739,490440980271228,490440978436221,427975384820241810414702718,244119770468479,261713567125632,244119231500417,525629111111810,512434432610435,508035312357508,543222907768965,525628572143750,239722258862215,244120305373320,525630184984713,521231599505546,552019000922251,516831405510796,31947657357,33021399182,31410196623,31409672336,31408623761,33021464722,31947067539,31946543252,31945494677,33020809366,33020285079,33019236504,26577834137,26576785562,22281818267,3664450022650534889795930886300,66311590045,67385331870,65774129311,65773605024,65772556449,67385397410,66311000227,66310475940,66309427365,67384742054,67384217767,67383169192,60941766825,60940718250,56645750955,302267762492004626020765868,274910391472301,266113224183982,266113223659695,266113222611120,274909317206193,274909316681906,274909315633331,257312835670196,257312834621621,257308539654326,556419732115639,547622564827320,547622564303033,547622563254458,556418657849531,556418657325244,538822176313533,279308438048958,266113761120447,266113760596160,279307900653761,279307900129474,560817778692291,547623101763780,547623101239493,547623100190918,560817241297095,560817240772808,560817239724233,543220758712522,543216463745227,279309511921868,274910928015565,274910927491278,274910926442703,279308974002384,279308972953809,270508584964306,270504289997011,560818852565204,556420268658901,556420268134614,560818315170007,560818314645720,379611858025047785011482842,3723878398533908715133967536348,290175846595386507745562846,33946116849130403926241,35421892403824187412708,295012731564574974149791974,25962752021863252519119547878772968,3367337155829698736959615799529,30506011840789485172599468301488362,311907879299243541086212332,23909610725211147210989,2416152815,4026765553,10469216498,36780085492,38390698230,40538181880,44833149178,3490025724,4026896638,7248122112,37853958402,38390829316,41612054790,45907022088,129756600832265,116561923903754,116561923379467,129756063437068,129756062912781,402469848453390,402469311058191,402469310533904,391706724319651455163306257,391706724463766643239162130,33650680691584670011667,31289353326164871090452,33650536567599693697301,33650680682787769553174,394124871286943072905269527,33945864629959086248216,191337842970905,200133935993114,472847183614235,481643276636444,468448598135069,481643813507358,481642737668383,226526510551328,235322603573537,222127925072162,508035851194659,516831944216868,503637265715493,508035312226598,25962752079892577304348280902127912,25962752060549764262585005237047594,25962752079897299832976133247766828,110874169646,86178107695,37635807919851809476915,379619974628471217820340533,93181881081063554290827707446968378520659747344696,305892768649057683332469050,2079954478262363281442927644987,111947714876,86177911102,110337102143,111947911488,102821105985,110876397890,114094936387,29856974723800339790458176694391108,25070326037989090763931326180462919,25475964284228668315065503156441418,461828554846805744978694476,473913975381508598435877197,494455678061052546466845007,2535607095586705494856107430224,115708039505,24339961177120204072243441976840531,23041778044314926414897535674814805,2060145022143449308805405741398,2476152119350389026202514690391,113021456728,82956423513,116243075421,301056917940763964056211807,5709682305685905030576451060872606052309700960,2416735832577565334771339530593,291385511383846930658562403,301058983994097024238817636,36750364204313750999397,20771653705709708026163038458679654,278084965896596592349352296,3268312835528038054057002471786,291386101679666085457367404,20203726420095426365493659035701616,3060342529211794655077981491569,85080896343200216257398988732896514421,110339330422,110339461495,102286266744,113023684985,102284235130,2436495720376259463441191375227,297423793991242605182685564,309521760167592166357209469,302264663006639286767128959,308311653576219430940381569,28042366043830084112771,229723062631056051436032388,309521760131563357258617221,1208819892635047853922058144707430148411784,33208120860016988361097,102284431754,3773395991840173693419877044619,308311653576219431745687948,2228521790234018211778360447376,30551231273664879989139,20690286317518332159677916271907221,110337495446,696979375635865440794415236090395668844952,2535609505025548435034754519449,83086161844304760700203810415336296860,478750269027835068952154525,304681923214942141158134175,484784271504135513069195681,10036489714051977944645109680655800571292127657,2535592586410672633658517983658,1535532158532876009524369463934031325434284,23446762641284667271572897463931315,21012873488846466820699227309609402,2535534550296548724926894313915,102285480381,696981374102783342633197795423551758406079,3819501137640591809,228511775159733241710383557,272040926283578101590135238,4624188246197036831724784671979066462242729088744005935341944310077314498566432042889384554877572664306831864,3923658566281194233097377222901780901956786670758732927487]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2308024233499814207323516897836437500603713837321498694620907776338062732980849094526449899819912396642395837998164551214543359003639636621043088888625230100398050898405782325171434628935496338569155224280232295997500974728023321060241124459112242453508751627449288643749265595799436169700371171968778341648539866161630386017678105113804399893942243746844035402701629038317136030272305731214235770177717628856129586286534950579939748517667475885096955303246217877165913973311689580081038948118035988197883301619157597390362554217509417727713571585258204722155818355336781696028644260364252290167665115084740914520294437296610647638956907393508766028333722044001704673844104091638201757589307133194302842924383666035114847824263142795801946793096981342989726684998870366663479349570954668265990489333503400844461299019600063087148234433372477672853304660094079650635977355152856544029628245562797024553933495621768037504190769993112062136573822862554022351142412192595284963537342488108730073391477846088244833700753445329660133022338915199729796639879799517702854883731306930015824917134642961565135426388888669419351559206533579854686506936268867466011517908028542337839306545801061600165891664999785979611915174319650898675002907522926653344458573398925981926090318643758111505374795968544225608120136131573389287745168907478721564939858193864074279067045137963476488941895615923741399000065946680895785050767106832315780895118594024712793908148522946394650661100067634765781635394704219585259097214185910141433119141134403111922711277457868505126108337011946796824891521912193903111204032702226878483901031710711029814135219823032931351228505212585595283631011348783787922734307577805353562750306659148181123133290112831694870057458369062340569335959718079778101539864458523385877692298401042188821910768546051348710987017872933921292227691725337014152416821472106405354350332791669296708295147302399984095989481273254925968799849332865592925699420376963500041104786816257866211252340425073162675619145399866778954353751555751099602665420584549991003707914574869105220118369260113508939968465576826204196220070547914473151675451792570284475183896683575661237888763376884627091513136326965216339174032111954291306646827440328534890050076702415493529049218979242504400714561965169557051125532314313165182976909204585625976973302482926125666777929113992121200806722109635766050487867516998978421449531129896866232555827165481641606324858342852581213638562084017228562817369992172115355177294212262388002605781682905522111482060560092447374764189166541673700319450125572804246860323686481974348325826548800402323341076374890312246648404144167476918378019991405671929698067546126376885460990382059288033544899922446729214461628657557411152262341068743733322109396296299094372707574192007294777760738821701332990442422857052213261039601789746061907214641799568181085246115090840361410861286762243671496346162691345298974312856121998896024214631452137593391310295400443091249775878963161671005368378705641650913859459464704776839335828969011465586732907884305217746662181230488366648495341132469016756812850021156129974622019146557019748817887542873032517449312779431786693556039059951528900484162195752031621455561049894713265877340190959912033425710638174414463691465470010088667786240001863029404091293521295288838560356943072667151162329770546868160685387177425464422200997393793198121428758354916807885942694289936104611481761067311277676218514843928474637145813408421183883717957811748751818496964708066463447871342527097500015854243159998632128738447628640713513536724524381977913299529937715047061825152868198825380280278220771799470379013590594131852083427488294042453444295609178302705907193132766128592668338677503366708620106943381867378300672765350738904403785336669069577173980612475490641487604469487789040523536866933594857779280802526195460053329180665549524047677897368149328240119886617026484852840697225858410989977553481691636969949875964047997224698906708977836546019965131784968294267064638008536753850571349790583642909965505647445304162193232672547583709939920288877121523303056213680327801774292386850553054860791071574197219940757067790251406397258024072203206658)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [565774329084988356569154132087868785912842764216078892,3773396000105323967912179667501,309522645521242307059192368,2535609512110016986025940718129,522716253564001804333033076292037090873906,22473206980309387091223429402202681,267197401387339808018534970,308304126367774272855937595,113022505532,2535609513438380717716632736317,37783417958417406104127,3783299521305122794240196153920,3783298312084155274431668621893,680645826567454980598539776853850388828743,2535592580064073812629827588681,308303240906006947791934026,2466236504464184582819367490124,2535592580064073830226040197718,20771099036028294118885597464990296,470287788290532664729211498,1393962081319453603595428578496590223545008,20771653708127116907505726464922290,170156843303152246869630417914467455675,105505985212,20771653705709708188292620749050560,8600633083084023788327799076557509,2535609513438380711120369062603,3644777174263631533926868587212,470277161668759962972721877,70456386196766507361027466607900889818,67797605706495997883648211980384342750,680625883360314897316262491129409117262570,15542781572686890725715907075480817809344354533058322487546433760666253705758449767318,1419777485824109732916424106554179288891552387597007951027630851520054364524094611498592202416667244350744157024573274875830749762559]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 60824137795049008762551494934026454703586188859257911790948959211412760641785924468280008143697807781897118707608855181486129663333561197096877145504220011617642819803769774015682123146870641848800443359711709276100290645579756269223655919318523008872336246405405599379482876228435948562383773595872543670555253215909148208011826530939192156831424103288421181081966775058400708828154270105581386799444877778033147851521619944535933524717083091011741373443586301497016937167219105203506212592319357587234129027748870156186777370311645203372228908694285671754194843662048945871149079380741124135263000765242888326429458327975607127114941679614143646192704712456866818765361635066984516348851472306129052461174670129310165635260861236676736664012874717623564863400032800625674922064428489328941148603250338018558038283979696904505270360056222242983284701906545311017542826192349102837685091125091930588710134590770100552552377215289805982254449398330076447996542417358401599693732164567791546615155401275771318742742878688543406269464188979141030394702259983126820333679512480330945802013357997812559973805512885440186106000201253382914297816446677517476555256242096507152004786752872660438982890210119678647309264088240362232851684379249194816130618032580688876864884968620168300396285854266678609769352205750451727950739472179162158601674242943661234166382036650571095873779588893852325272086508727276658422859653616304192563411922074622085443443030356768094359662017317504821400774314837694472822770292144056298790887344284554061759292639880204949484043130882409177223191642258299798354854203311874978802970326520750685640256415781744080532459901789918351702023830876880224241269320590006868016883931653441458540313486211632168894464235958691805275772874185262404705328307558950896621346786434979623017504441700217324676435919483675234144201859182337185750904153281897309359657961469901761527755037895991228784448995380719077764905273496728094316999502335411562278034997127879279870116582098857202303198898630751986245843550618125563225002729343909228944680073694497815675945298646769802569404615407829241267910881139092063055200186159350568551301427817886778263528881705404074678092466535900625712047349133631629094779168084210426536081219545608417053749791737035259339136916443044742374202910494316954823804336703055770114137069414981759628672705820534893231137350438977336676481357986473090219363062508653862409464321093531411765878157365770434984872194982449775568321272512031081526257606026210697077309923466160851821367189893722869308120051025835256440466017379296394532556411338489211307386334321937003560423206578034841385041754922102966278402825287681482332907255725780300347643894378004279309920651639644433081564524006011039582901824269194692106235053405609874896712052589399536723171796603378559788075845347943880960889345660734099379822743754805973835750783438872907920503304359136)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309522645683378482124133500,309522645683378482929439869,301055294375075096216507520,84567037058,3119739471842978618173023196291,664302963572076130396118206641637491348612,299846663739403247293076613,309522645683343298557351046,93547479530524013749917513680498078073007888340110,3451184211122412780531990589943574735356881986194964084741408849040529,2139382857244862184151906391186,1507556821937203644390210827978399384155736334351021127114026175210361683477839125852847215782,680645826161727554313344698854611398825129,1992894264339822927009259099388007521129645,1897361958552226585898337387549662537366434454988887519134083357594136335165592942,348471078423137921349938115633373815903599,170156843303134111801726563360926078328,70456386216624323169345438786670368124,93544713905960600978407167175112985448794389681565,1219698294552690255919228737937366615791009,170161387176959206638004697094633231779,9188941602493150141293538676653743933510653351,2416744297419774144189433157032,309522645683402684265076137,766339853645185835621400002976049259270374282775762354,1043058414439356633825108923448709730546613729771655008463154655646891254259671578253522507223,315253479487340142388461905272163217046081334496085659287444044614761810305791209599387313503467539277907432248055266,4172338625863643331613287756916690597608406648061433145733115160087705372290535813429504889722364,51428123519133019924451600245058011659014207776537748507137535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9168446960507763486476424352111263667669629029682633307044045855049117181709566501311132869349065997982610266844097878314500402158888815391305847849134849263559649699585080399132951288492445868493380171108242762594469258784564991318787839229115372921309838330437844249229795504309105697469553014273158790375017540769130584122620708069577246214899607108941486076186194566004488147873801315495167422842595398070816014671655847689128932595086327312742650417745332173613157409484465675909276211276764555079676019507704586951253309804416583612704334089626213310040354310482903532484257225859420188026063042866067507669220923823881826143025409534483822509035510903707225774411350623947998802073518346192577347566057306102619935523555839574409947756968494393381998587587229779563685596697696789088070037094380952006694594109044504631589539191394190369436857298157936806591473616478844677656437418422190097776694896764711875425002704988700884781767069011854589778828337507783865322883279075202156450661093871911798272558385145516950871934661015683254377532087665241655981048294336587458848482534758872968309613432677006501435809382462906785333789209598990678773757084868286680926853022693816599449887070066251201132189222384435878079299765796456998572862928387956090158270147336471411367890004127948456931391552205609632312909067484420630817734832830249695149209745922648850775167816976520720109880300516957470092073371476180393767131675640727155515128054779403372404850187653148712579822651496481925955851395203429031183740481107258829728746920588470844399769103764879304089116068916176487265956170127597428705750829820436121973332352141100667585137267310362381677455011770659938443917293146152692442227464547033050346651523545381287382383993394270866988737418964355161032314378279707405434154775458404375312701443185651103695447253237016788836658335351506779925586142565229784264672589208309821893231278521102600503710416948783133413379686839921264958118147255068912600838147247925107052728580971356413707540978557370184120253415562223856774928013838846115634170092524960116758009669876570945959002161101367087035055701969814085986474759374685905139155375574544252808504732320015864027331394764551639512081854954570973303501661089262671199724694884490124042012416457124230965152234284576849841815436924380499244250725991804905593921624852875091998932294622790516969220336707495014179710439985102529646932154108055414514104905165608343775922610100341143424044095316039347587945581726035097901413479115812472317112447356187000547413303936138003756623968120420455969321730604932439600945393266386797170728284887981677046654602537373113278840555634757105768972324460391870845883479257301143101481114442813197393977968189784048955063396670540829218819981676626536940409014980418454623666199512337659165500035412016405282444807600)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [309521760131563359674537587,233350725533615477018629749,81753850605307540441347916236635575927,2535609513438236606922576860793,105505789565,3723877189608053071708579174015,309521760077484981921519233,309521760077451992008267394,170161387157184808187556202357419349639,421287135146778903873534007561471525312119383080367887558747002619,309522645521242299274335997,461828407236833154376341248,3763492480381354750471275681539,10304702164991478401066422056654596,111948764933,94768895750,301056475002715806500067080,309522645611327497235797870,309522645665370692764243823,309522645665357482517567464,2535602251470738833650763175913,421287938689369804277416467539986948812140221326750333243509610475,10304702166201142054406405964437487,309522645683343295872210928,20771653702081897369456455469701111,28272532426535712897251787892669791800230272247692881743023639673073735679]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 21566339103182325100679208290848741596268252510296000340527709881282213012676028910914099395814109090478338787665960740341854721423137290045461793360803906987636409182971245220881000213632196700956008934481466736998661193183888161016178669383024854145729561506535999849144413438598879785762727881407444445980251143040621124438698890390881095483833287226927385265385986446240070227363608257099155898942053169545918244053258101880398276003913321581854950475703627065589150991020723612360504868223158350853215410031849813107415764419626588896590992009885456212187729972476264869448580293844455868381872201596403416145437791425757206805257003720604818758125761768785822795451052984240929422979698138405539336059161448084897023239335373658976122392518342137289804497682034797617350627537102682468097301649533290527380384153062882307412205949800096846783452280516283734482807439017163563092495052456353693869377577672609851690498315573120130833829835523580478634051780586770694061858504658348188557775462011041460765315306059029410584175653245835819950692570003819855779795872304570773325376390577269912702578994463202084386759860513283683033112171058455630397428078154322010078471541727581098476354640296616818581840122556984081321164956132532622471608406783457472877044905224308680027449857707487996730970505037339418923450714909905314832017947291192450582332085316805701690173846167169675191774893676772528638732539323390300391563058861802413587234669200510441480019163299347934191819936083517720985215280267511732276212532173316504500069954617114586156898265885501413867635534773500266682694124940194555067542479095707467123088133362217304395564494440091360356828040203360799081355891089863506570983444507272166629413972703724950499079133161673045045485564482776766902140517894651251773823694306777697973529368654159130638052932114172108416890631442944027501161886215432690908294104253311687723335402311556216459295316575824047471546682361629693632175492992928801494887084276984734377472729589125953966756415581456407198942087203925923221131101004359224648616033779290167177880325467422955513281941639050474037395860101346121034338949839045084498536483718019074157422492911239519038071108406140891325634948588172937769554558169256642241663434366969337121832566663143537432031518755119016535490590803569093599559870683341837056300279246265559809602154529296014435883271067763662649929375067529544268912515271541110525165539318619057419407410298486886926687042462984139868136079992700233727278650600944828849143392672019072183750589098384647135598610368420097141540612933987402641955590758958007070333659687897906158986465885773594384372495420720957100145579685352352420966310874511112532053285253553263597122643705772036007875826832847447411796833998840824323181068507484453350071098397477763797033559888057220846403593449177869242953937307645198086120649994844730573983156436303103564)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51426652239597034164249756782406192054702073129927719843698694,3050424501049752422387882792967,37783526058004213340169,3773395998924588214412358719500,111950075917,102284040206,3773381483992414502928971339791,309522645737421677652580368,2535534550296548722723844036625,25475964356764217491936660864538643,3525797111177821447951515523092,114095003669,2674044785940832235261180188695,171484041819869908078098728275845191706,3723878399419406515654096590878,2535609513438380746302056536095,2535609513438380739706865817664,12846432577157530063012715579229022490167089221,51428098924368174418403420230230497736633981442076992078256370,46773449806549502104435078530350984275945695025399,309522645665377284733540600,2525695103050705262467712063738,696982703330274003277621201394617241901316,51426652239597034164249797323860063494636196696043058394208521,34536232493505190304011,297430878405763610013014284,3050428136091370625695795517709,2466237713242430244858865785102,2535609513438380695726400182578,2535609513438380695724521134387,3169281252668854067275066939713,17931819192718556835133232883603781,3451241804384594394027902506469792470520278113676241035535300367391206,24502408684908899884795727566019047,2436495720376259463441191573992,2466273982050450724810612578793,233421702778816429684931328954846329366891345115702991490047437250475254225405,272501637565885139702936858197148211711]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2967831016732214518652233090130411635017436392423619318303731237875305611202476454391700456200761743448118346779181915634444155952681494038196260745294744777888457624891632360068990908530547641232004789673688843539204595210164725209810136413772036268251542123303506003348216234357886155060153932110997180191494166276008343794265782928301501903665975320110983188849085383568990696341498763821829596127508093733676467272326453745479877957129808045457816601836946377531277977643026424327360409227791127080365634567560885002899498389941933208702926961291082195296952389460299129969017883974497471876864099307601132205226123920630803735092978027771821066799951740725055673113935569568786503101319590115528939874324357539781510467950045617392898034571662950762810929018250288362141128255999723276636367061919531620496004493394564973044396787351152966811695209457050417819057763670384824737432008229230136573897189942780854014215611281544161033884019893375615740720653728338221257962210003457280904046740007454636586883037218968576391107187988013617771654834557094624973779055094341633112781692942494573303352415953802528293119039823720480013823633700347540404956907372233054650142348039456507212175803181948668338438663269585917199520773710752238893406964597208216864876958424977079524429286389158238661591538238251776385162803153199915382976326887171742029314338083654377841394174751798856492205637799725554137731189826983839902908744845896548782335527727321901067523601930406592151371046432688261599612167915472986527987822264932829201510065776748038358213077519348985691251007026903353720691058172897539774303562599861008741715285667164282743402770109128868439392886330524133086055815716046870565830580362437510550632362372576608688017248455833917908900385501833776197144292718401689125327921798244539533622634331624077132830523480462854819571322962844164398229591675879192238433605971209034067760103805361546990155067806444135351351194900586580887522212996469871212020088376387680018157147306325923265110579988854695662740590872179412640934228611741424213042193629225270255853464224175633108552321762318946599860578283754165531284442163186439127392202931575669186374386093354666934166793365400096100569684613188594054849204896313959410096052290684768911615468569324814383822247684997143790748085991388864311887158491581199677244141929877170265641304436751035732209287447264697916825489262108295505812122808383147037089193589335884436084924136391692513930661512044806642529957158500414543945575157969745235479699783736539485656201945800357280267556094213115372756940167472480926493169184625304095173289858603692688554812575093553977025322019858344187692161811888811959306404810080355749452650028077327923790135490982014443371155886302010498669392710119968100964214509874661760721375506237957376779201965257599447977781922846119682517677776201569543777070076908749793943248812)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6277667509716434834503143732769695498988839635260849691276,308303240906033336071002765,2535609513438380711117683923598,309522645683349892941978255,309521760131528172617112209,26043228021892487421968038046603928,37192671561568915331738,3763492480381408740881655831195,302266581756288516842920604,37192960000856571288223,37488324078818037897892,309522645611314291016178343,37193104116044647144108,2535609513438380717717438044845,309522645593277903078922927,33650104160455031429809,2476152119350389026202514791090,36602664210315653421748,25475914766626949163754738743679670,29856974740725743986936139547646647,30830530399284500837764638853995192,4159629665732441675994727586490,301058836456188620449815228,24989077542822864908519858592586429,3773395991840173693417729039038,70456386216624323759461067773664434882,309521760131547963826412227,111946930884,372358007887384040822151878,43204940494870398008804077117526121160,2198811232685478125122112395977,115170384586,461828554846790351815908044,3367340786149004507199608330957,59818018515166774244110451217749121745,30992789678531565930422283925428946,1938453072505124126963317885601132298509012,2436528362258832773967503989465,479948568225676996370373339,30506011848043778176238361639557852,479958604479581744309410527,70457359891139638563532955323616926435,110873778916,696975387951878086046353748768250269407973,3060266366442401038075685772006,115168025319,696982703006230821012279327862065770961641,116242684650,3773381483992360453135567297259,3119763659362643182769737046764,308312981777792938081491697,1257893376615039338133994248950,24502240263406274219370601326877431,3783299521304960605267365436153,114097167098,1257898213499594034883698891517,3723878398533908688737902828288,116242881281,309522055369566930322856709,3763492480676610742045980367622,28558900509164714133691705498049288,2436495720376259463445486869257,115169991434,3773381488715303467134850046732,84567300878,3119749143249625618192473398031,379621450313938518376618768,680641837828544599656069614922436250606353,696981374102783336583550534367036677167890,28558900509164714133691707108662037,85080734083956028483959120700346538776,3060318349957280364977865235225,77103986340849304360926141043612719899,24989077542822864962569651996105500,25962752060549764298616000473766686,253892933046530587658666959617190632223,3783299521305122734857977961248,102821305121,696979375635865440794415236090395400510243,2080014525801965732134944946546010033036069,3109780340941191465814249511718,3763492480381300654491941313320,25962752096817538850997489246411562,111947455275,36749337333016075901742,3050424501787622185336264858416,2476177510334501825987165657905,114094021426,309522350517430315079473971,113020541748,110873254709,571742174032912832430850755511723606809398,28558900526089675536221329599470391,24339961177119318538449306784013113,461828554846790343225613114,29856974723799011120428926998321980,24583548243775866126092999677254467,372366714822651027402136389,2466199027616526871086307973959,30506011840787714231125196656089928,5397335743342004957008384139956039195459459913,163514598081719703039442570109407992653,305893801864919384413313871,307104349844871064906373969,2505873560773080458285393648468,34831632655246777523030,3050424501049698372594478259033,696981373615926283982748220930853237168987,111949290332,2416744296976998197031158061917,252695751842387430690397023,680645824944624516937202231289189549874027,489630011036498777707060078,10304464406751048211630740917885809,3723878399124258614864468777844,32470161148251430591350,2228553225847625515833628433272,454574999821002989960436603,379620269776376397172644732,1747775316915505365225059051482657567087491,37192743583977506773895,3783299521304906568672933288840,85080896283817780883480220993607146377,3763492480381354750475570649994,114096774027,2436495720376259463439580765068,35420667275173707651982,36601258895891119217552,696982702356688631741398027796764844825489,256314707179050564647132050,383168100815253521239532163320635263188547134939372435,83086161844304760257265753474571836310,168831428945055554463993205817366289307,16772098722737419833344466591986353492928371612,4540129834176256926,23909772878986988362655,32321614270791040506785,3783299521305050712447506160546,3763492480381300700669818608547,25962752079892577412450068075027364,295009337021325854984936357,3793203037191682791817545259944,3773395996563116707419159272361,3763492480676610709047746141098,32026394321216353147820,37486702611429177891758,470287197922664710911761328,459410703171527897864084402,680637185043761743939122031412482794527667,33060384698677232180149,2466254643221563339705142221750,282920816586794545225931703,2515763782460643896209788115896,2515764992124405331381382814649,2515784337298990650455976319930,2377133843235266624495679708091,301058983453581488350829500,308312538371269263399066557,278084522940468074709785534,2377115705658155273129506905023,2218658173032152630233998302144,2387030109256473972392024349633,2466258271770738309985568299970,2515764992124405432539136924611,170161387157173928150219454293667486660,2218641246004390487587191790533,2278072040624234737382498507718,170161387157173929478096797224603491271,170161387127454899856350316260863777736,391706724409732243803741129,2466254643222374020623417744331,3763492480381408751883483225037,2228553225847157128276899797966,85080409446555291025279223808734010319,32174472690159508331472,33945143970446965808081,34535655966783267249106,27451890065298370403283,34535655962384952007636,29517817271173190392789,31583672463447323909078,29517817271175069604823,29517817253581004348376,36159672105764133968859,340930363327552033328274396,442485446296811935570009053,442483380261475680100228062,319167042423477278177631199,324003335781555780356021216,355439244482730615270087649,423138205676134613663030242,372364058473490014717516771,379621450313938522672110564,297422908529495076428684261,2971186666981249111185874328550,1257898213499540007081870236647,3723878398533908715125376588776,3763492480381408787059264887785,3723878398533908730530352503786,3109856503562975099229216087019,35049271596843900279592537636477932,696981374102595161235098419262847787506669,493256788495342665231178734,493257378863210619048631279,4209126711137056274081923865585,4209143638755366494641562393587,115168222196,4248752881947676631531862563830,113023032311,104430279672,475112864947218479671548922,475123491568991181428038652,106580188157,108727868414,485993197323750142243904511]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 60290946533409615344433924046876111453492524472559265134227265271207774161729791103416350473477638995652166131762272229397237913910848941490439642655796576320292629843366424526846882524199839247745517048289040890005051260217994291866874110945293858048228619492010356019053139850114145616713411756851521322235136545093721375799626361533214088074405544854544005653476747689960563010761974746135729041742847226410075091961149296377535472799127329034293136810500047052677060215318167223924674162030603536892496598523972411103290338854672362280754093517832287883165836952189517691682214630545461435618244015088977068039233904070533182370216130437749172785049387729951692752568018029664636163655967184336483236858908095726918398314203906521605623372305994665340862293180488614771106227068883960194053764416696896392543233722504308790706827577752746789773500360571643757994144140236760640715379227906985248439269424262683942823582455972307496744698016171103878565612786417850160115493122709697893410201083921425433526281490650088617715464924034807983396202223456975373961814121744850872633998861758003799734452294136276213101194677301279622505896337636591676719230582016842789575989574383114522386427522311316585566620575207411214257305421399582059812263954420619223301136169135204448922122653513107555906689719953424029697981808118257932729159510207390960319925471013757708076454898120037710899294598597183206879318804697285988789089523912558587516176216873981772644742905613301572932488846989332085785244285812510442815738826445728217782826457274555474136210670917981513839971595287355043832084949326031406124053713028961866367450361086667845846372591749517546854657199863255281306205986356585472090781914246797651365545631245607282607501819243767336776624115992460339531419811418559718016221485079712634495616147354052223039249146513718855556584410421798293099000305020895501192137073710122694490671755447591643353964034961448288115447750863484808362327358263664576346600177092238745892672296060676736855813060178076567919613755876684415317943363395555264175379344605148301316022936763136654772798001979602571702920297932963678569552191381319775363391856126253973111179014492156248890902667019643856790159422195430321443867005787784671849360965838619049839489096564220834312524512472068101785078731922617713456683579417120861911780906250965930504388860356465820874902921612067336243628574070124700157389111229116640750981730033945929803141125445250789078749881466486156496478014261558214138673410562912746144202516982841434202190100607205741273374093341881834577417082042292579607581607412376469096936429205684371643912317352997622059014332406123677714350703841435378620212984274321947119989119917694077795261334966271735919231561119028020263784290070373014118589985291728819028313526847549329615581266424938280051218228608337886237320001237085761278034284011894542438448277346289999129460854837695328806747220381833529011622170027316025233971794503763405560273026167032215834617599717797594362658284267943897612174359076688179086150857321788524264179625130719184019835457316354899707348719594216007465965698583405166967777403007888312356755825387882678431985083350134178842239096753104463911001741459763366608419623543810728034042152027152554733913310106609705196006544141576560918873301351687463240674813185127778451081877921511864459430906523296643503412424831365441871383664323005368904313891011397314449751756659130152157333413575058139309123631421232503065254258290976241791178488238739967331139972983612153281055609265614419309028487949706411965632572023856779497032310428245996015693364163140811381254102554857208844475804245559594473825493327239774837316817750747177639263279648718573761332300)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [489619974782594029768023040,109799382017,109798792194,109798988803,282920816586794549789334532,282920816586794547641850885,282920816586794543883754502,282920816586794551936818183,282920816586794546031238152,282920816586794546568109065,2317694585100622522853365128203,2495970040015913428738102270988,2317687329479453326032143391757,2317687329479020945277100760078,30255578934535570725903,34682797512225863113744,4863988756925357075,25680894517037350788118,24795270626727871912985,25680894486251025210396,309522645737428285192543262,39845561740338169027616,20284796639806441709928712057920548,1198451700629332496592531135528,4169536812676645655879899421737,295012731564541987458784298,2080038451905889861829583647234448985889836,1723415658132555312354313903152,24795342688717003562037,278084522940468083568155702,454590496815459948310567992,302264220284781501363100729,2060145022143449308805405613114,3819512132756708412,2416735833167861145145346497597,2525695107773648276458404781118,20447046011897116604632826269277248,308312981777792936201657409,3763492480381300689674971225154,37192960029468036308036,286545674791597047582170182,167502525477800362327216208234809531465,155537688445777277236064237862169877579,696981374102832883205835612903788915727439,302267467019816075650636881,85080896313483610685307660605618068563,2416739461273719753907621895254,229723062631075843718978647,1881891329073773311748234583128,37635879973039207881820,2436525944407211570107343936605,2060145019929785945975989378142,1361287664964085383856515655645141333711967,85080896313483610685307660605617282146,2466254644403037698934866975844,411048357058066173695499366,696981374102783355927101626065837685742695,2535573240645593299669373328519,277154422952952319775224271699651992715,2535592580064181918812093324509,34388838702500582399198,77103986340849304360926145442464537829,1257869190129599562512445381863,167496845283880543170105514426300275944,279811905220486822755186768686405524714,3060338901991559888233251118315,443691420259010822885678316,2535573241531253212169137593581,2218658173032206673429526748398,2416720116099134432634810801391,76740610311728071337605058580346837060426999879892371410984186,291384330143556117121473789,10304702164988674459872449950358782,304682365432396758633717002,3842681951956134581177951198476,10385851615280202687426567234559258,203121971115918910366686491,3763492480381300674281539542361,2387020434898185801986774015322,24989077562165678022353925388541275,10385831797359241744817104956595549,2535534550296548722721964989790,2436545287220307378776486649184,279289906678997778231401826,680636517184281176642360187802761217318244,299846662153940440689712485,2218658173474874488003027541350,3451287890364642635196801487138514713436812339204563644831070556527978,3921925832277013384419533462892,36306615475246240865646,275659880251032605258063215,6277844127807388629739898615335236391685701953326439669110,2535573237251068082550569999735,2535534551181992440460926033272,305890702469599640033041785,309522645737421678457888122,95841590651,2228553227175809090344280792445,3109858921414632362678089489790,26043881727984345999176293940338052,2832520458062155433599218326918,26043881727981984815934859117731223,22392978635996709780170508754623898,11419293828651806548417125472108349752186510755,1125473186273193690495435806302118689965776031868657063,2287986436843855914930518728104,9612937585880030404177053209725538007038655396531092528560,117291216067217618419757989511375169434893341105604,309522645611320897482628550,380168002392596665094567311982422365111180523290697165,291384773153545293903961551,4107742508908420560,18662045389796671148174191923305937,295011108088942715088805330,2228552016921805903403476983252,85080734133499023252970383310096604630,2218658173031323945910450527703,2535609509748491449034037272024,2139420334093258523610740039129,345601694843304233347258524786789875762343050399894191335121240141779643342306,309522645467177120492658147,309522645611320900167081444,27585275530803593029029814809533926,37045314008291889782248,304677644146914154834730473,295012731672674566862413290,25475914766627096899847911732518379,11419370051901996838603929262031075778223152624,295010370201160965587344881,1328615238961551985237876870321291205549554,85080409585200949090504828480282992123,309522645467177112707243516,309522645467177110828195325,11062509097488693951017125307846798991126666751]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 78910509597178333686228862009549996630238072053997303970886418371176688463231621726777160361112851495946905339062690772734080880988919872427856937201842035066299744195105432635303482943745298495659711669093274886017094189409846595841076461600089596998848386266006693782625665112763164611005850937819420637897593741276985934403999340427691288253066185184660512475942951577241839862366060641268399621537328171402903610379514620262168848347854295369531033185013221614097209205539757162856660345990918258459761325401035718837223298339310687635082643651977149994624571622432774352488882620392974608596942194514479416388352783708466542100723687947861974082569157236931090222476794189139550442557858831060903542339620447498857741839004731615762378238890189678480428435659460731310863619060747186210645693669895364842140455158100179044933174147938428816786082232557727842895154814708629761680974755996588937830179825341224637986606814347186163355357292911960505822173200268994629444494628666661025219386093510652146324771346734543599150972933718527523346520783211002787046163045910791891926910660162741818404043234231576476716745113771477292515136680985968701267922204476680146261843269543035158010368010116007842554888331155387553346552913650155736217562209773380323327494903489775156797427716269299782495703424604088835442819034687513872627594443614974554462971885726731723348493447323324276980215899165798261066574146871699602114058780819892222699551000793955440523322803391964357466906921751997482990318684663021623043851299264194274909586667598318277706274498416955909782392197429550973760335059742170389182422444412006266524500916183521939590662968794756999612375027043001906842310071981111503129688334069673009863182841149548393465150861091691332371388010778488911588698524060747425688703526777832248773401273300585828601229460284302013043309042017696292567830929515167209348781762805835997029653597025677673635683471557668767681019710528215152542253708087940827887878273206990609710764780519228475387420525158013564261019662496455459607740655413199369676148773408698278208424647958187332683225478451691585343099886821612240511070121646514287272838818796732736993600857659360256953586984943208040488496606494529915589589488148599309650409536854949265613386000367060038683860164196308347997315285188953126077955000203501933417608095085772629124298346232042694356004257942520495710331266850927120130087026547646682255650718090609805827038518658746002510450922559869334933069557487692246890748412728732093457438611188110484730815181403110165898448764735736397647379101068486824647238889321293759096720841688274590075794459906680585130408635729788534052752337613804454822784591824762569620939174944433301837660057358460188322561853365743917800359709569096028926439187403326713378789660418387522331541541901795383307431195252828048264023294240588095946616470765559969553146671589414838249578664422667781456964481555831199473981177566614530059276561517977831514337693568800717033758611858140644672892271018828762940620534513658966691052092523930785600131516841024837853722140674103877990907053177326423819393570762258273870223028114136092090503732291427302532351454432431133630078196916217634523636948288193213592451798359393763942438742625791238285930057577515807352534096337972777848517742312477589869481799863823502700)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [299849025210844260129283584,1350403942564537833399225782042702287707655,20122596786517113258000764537806348,144902403650779691568502618205111721485,36455018197933184130575,298634195532335740548816404,34831632655242214120982,19311062657428357257328349210713623,35126023839124121132570,297428959638095568348847645,29518339723916216671774,24989077512599129068293971209985567,2535592586705766480249178594852,914746799889189085788320324952080806714917,295010370201167567220514342,34978918342278345530920,696979375635865440794415236090394057907754,309522645467170511610945067,25962752060549764262578405214035501,276876482834883922386099760,2535609511666376301565629472308,3109856503562993133419739553333,11419370057883928557015418172918131317833735737,680641837260320210849177688211651086851644,290166990302589735440490046,290166990302589734903619135,2535609509748473419229479870016,10142403264407387126731452154551873,295009779833293012843765314,696981374102783355926363648201103472467523,2416720116099134423836301368900,2139403405589468602703200558661,85080734113695610434880810926969331272,259947093583189105867267658,276876482852898333780483659,309518217906306064357269070,29856974740725743986936139279146582,3783299521304960611864435203671,24339961226686310250395827815456344,2357324384901914691888170344025,3050424501049752422387882270308,11419370051901022926416222815505384509336198763,3060335275214119078536250990188,304684728399065841694842623,3109856503120091105275994414848,2228552018249989541686609059670,10437973914334190325992995539699099234257346392,93546855044310946622129321229479845196507011882846,231612009524447341518389965254887800068608515836003407175950884003465085067126,2270449032992933821782380903406934020235140,2129514395926921905593511452566,6277772272711426578954073245190367378076914832136398446502,421297380333118209471510040306273672893309368792346434991257788393,914763418403618131066232250074879723806705,2238261111573664592800511677648013672162558353272691779176803165351375186743500799]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6296289870105056474732284150237936541005786087867277435207974678392759251256445500396392834602348665085782217917512442032435269988440730691012776169856745451695168623071130642346771451316527665103359926545654049625986148766355213356858805699879516388636678861121933089174091507341524080938705719101880802742265027820197733310252152508610643420572204080966855299345858602320052605207089257510813634919625148338717121196131303640110150176016847982008445471261754642822030833510745856375927624433200504014327801108676317358799512441102438301711207799931476086060412968855893617574566540363753795704305411950814325621827880759441782240331948336026646011450374801767292927347469962083842855935218551072639951209528668913811088864365171042815813674705433119756481568777777803875123586910257880878875165070637333473981720288405120422827918163151742986264200173222688117125164806631416702228484311540466422080870301686865985908933284164104839922670322714848665898598977423809565240872448898687451448349317249783404779874385579005410674057031178197977254906138999526480337891992752679343564318998654691254980229600993616749913958363212121941515339220320542903788086073046109076871285051640472652155763526366861661072224932470182020384530444573657055933618162025562409451109404246610178711529634738943162604283968557502547911245325877235885678398359718179735664688833160368558723961752784614350575842336014656824046209917395808059233130711229360786624749279765628957373356253707095111773878574841925813451914644135630551419729052597385266726081454708551064863749761434773189168932560760905293205882373353523463659800445860443747053070825402663545518267611099792481525395970893408830204103453424994505563279765820834673005063585554154154874603817652285632512062532475609227769284765394688755539087362827544340880232485545877740184851890956560555877683487476688876451469062777977136295666602845491501735508032783359919423726518986493672510421992001093164660648084898921467807346749503927549651112972691405343266408394476754115983963791576704158297453124367155801713411281027615424763319826906940500815664602190029944366638301471783140089136317842007662515226424330872529893920359687417054238665778631335905194659108845282329279762454136391991625935134359766935843294416076774155796746070547155036650475604725359350415183170193362740753284379796754594710558800343617292781603496198941617647176256303764935050775791437467341084416204049636184335510234349159435981816224690647083660060863949302278346901031857007653679203551211369525214307879711543316935493004625016990563247285292560463486151032590775703384888767956175539280360740352822246056279654030664104282732237215406075312231298630496014044380526041414946009761172618703143490886998601009468142003022472162606561815062375043174881973083610107724409754690165197090070236273856051136349863438331898333632185833506286771766299073068249578703767210781618449660448769390723194507610146943125259969389155588856337946358129314443213289457867338783753689007827721931196109039345262282542758)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [35421784130496021438501,29856964820279730287453196325003303,11329998275099413043622835685104440811803910186,309522645232919560387010609,170161387157184803759653009348942372916,461828407020607583086944309,3050424501049698372593137066040,2218658173032098587038469857337,3050424501049698372587767832636,18243686561005654557808087485114705637470838849,388084079850297963568537666,85080734083981415483268999769270231108,170161873875573619103547304467024322631,3423140386208718921,20528116209849976061403708368625741,2278081712621087464774601809998,2466267943767591037377671602256,17525824341162468728607610947969107,309521759789204022328336469,261155133526676654541414487,222466703393909317098971225,233349840089919731243098202,2535609513438380730910772797538,67798741600669224645452894423341998182,3723877189608053051911195861096,309520579431856254428029034,2227012519653604516969650643044061765902443,299849025120701881922101357,2357317124706043034587751719022,85080895838114635599865756829499793520,3763491271455481086042254516342,309522645683402684265078903,3050435381382074904257051631736,36749391391605303517310,291379607651042834439544959,305893801954896804196720769,1663987281658921707677504774275,44214974365898902536844484252674918008472383725701,2535609513438380704522493206662,2416735833167915194939288625287,20528215254729396253992505972138120,44214974365894249751705042562472903095274088571019,64481527938966921497869624522338571712732813491945415402266782,34805872769613743367238627814482079,3050406367162404153156858978464,3050387024349290319090063024290,203121970107112593835696292,309521760131563356989202598,36306507388855183974568,19554233678300153756698561294377129,297428369414349415783276715,309521760131563365848555692,2436557382677474330519436206253,3819512132757790896,25962128096456822802563099775246513,2535592584787124941598610727091,2535592584787088910602568507572,155537363828188413600471696454991487158,2466271568626570575564973416631,302264220284781517201023160,20203587744205210467511671060603067,25962742176372263129407868882034877,5665004573425161177170812983153790784528588995,188755243625473333767035448267299758276,2228552017807249618943145877701,37487819466748268159177,37488107906052837646544,302267762492004611255804115,2228552016921805903403476590807,85080490189924980418096507144166088920,170161387176995477069626962895728025820,696981373615926269470767868599715203162335,74445774203715786664649797383481401569,3723878398533872664338930376935,459410703171492704633397481,2505882025615091074130676818155,745385576194940383405391461225181657185387553234362605,309522350535486509255925998,27585225986602111447124855753580784,3179184781248305345582339825906,25475914764209097524529881393635571,478752777568851908727480565,162184964348604985494857252019271508214,2139403405589468602703200952568,13630789516704225927292148277977339,253908023169185270478725872963636601092,3723878398533818590357076353291,251485055405562098671296782,577188687043804881214510415249475293618460,85080734083975374691255843334925361437,36602663981589582618911,37487243005998113792289,37192960029470452228394,35422018535405181608236,3050406367162404153155515982125,37192671700111676973366,37488324131611509563710,2307798318193863359834839327040,232138551969911445382242625,3549205980934086978,281713661888798176281108804,35421856179289668886853,37783417958408547639622,2525689065948707416136997937480,37635411574486292734281,309522645467177113512550730,47815762257045511872843,19960278086147424687330798748311884,459410703171512495842435405,276876482798848542256013646,459410555597586292834476367,272040041290279719398941008,309522645521233511772430673,459410703171527889005486420,513811036672437910421021013,20771653702080126085675614175764826,301055737187024657055359323,302264662988605082016063836,454574999820965605759787357,411053227052551430178742624,305891440501511969968038241,1267801730861713414372449493346,2446459694656197445091262079331,3367343204443599790203704844644,1238086335987229865071686885733,170161873895369779399574727617863229798,155537931874327154052174940522367164775,3723878398533908750318340186473,1267792054142494204109090365804,10304553583165017636569135665095021,10385792185693475230774514389131630,304677644146914120743428463,1393966070788699087696407362395447527481712,10385831800987052239343518724792689,9087618921352024811390322480587122,11419370053230332051832299592329028817499988339,25070296340730316931745904729923956,10142205168611741242949953351459189,85080896363065285472934564519535354230,83086161774936595842370646887915397495,85080734143412215417198796830121140600,277154422972770233947747054236986679673,236630168396478300087043061359214993786,67131287827721168169719828957738574203,59819560017913150879960194246011724158,249922448552422045979533735536020300159,83085512351595613066579389929799950720,2047375332365407684828060050250197219025281,3451264841448396890916877671773692834167892539866898999998989737402754,658855789354739952179614824804237683335563,14317775398827192630992840816747663542198673804,128617809089700860333219428829049656055407378112913,696981374102595161235098419262841076457879,9317956058758073430759218042018397655946250032988809208222,10884048715314325628355752232313456145353417122,2535602256193645803446979043747,28042347963452552651173,3179184782133857213492353769894,691534862065506381993547226121776928301480,37488252056408372060590,24340129601038615233457584094716336,631639182581701491216328069953291956658609,1677063049808832362911214730312141564551602,2535592584787124932802786140595,29517817271176411783604,139587679539010991618061380283449617961382667723189,170161711725256063757795003500927918518,309521759915322405422932407,430393531643407235837731257,25962752021863695295038106232693178,2476177510334213606610425717180,379621450422038109479051711,35130401162714250326662263813972416,1851340786573205404646491160354512563904962,309521760131528175302451652,1328615239042711351138387875717699641549255,31288920899224704033225,281711742544706784499868106,2525695107773648283055474549195,308304569071606643158720972,268410017024282097609384399,37340209683300512244177,85080896392779479686604555134277329364,2535609513438380704520614158805,299849025319003227543577046,36602663981590121456088,2377115707429132776198171271641,1306833179064121069555352740368888683045340,308308849382854663074554333,3763488852275622205095306240478,2535573241530982873046192792031,309522645611292308568744416,309518217708024505115255266,10304702164988674333771660383986147,2436525943521749829174854394340,2505885649293406934004113482213,309522645737445878182715879,165508034357877941549331317120837100008,263573280728146656814146026,142243623358559037671174720148808671725,3050424501787622185336264335855,299841940489869561345352176,232139438260495027335864819,5709682301696517132684382194459074923416297973,37487243104964090765820,290167877601823504884572669,308312981777786339131892222,2416750342639168027689717211647]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2073211722057170139671348649540957935676088019407652074536378323810941041249925823374746451481548316552879347843595791995934433717965398688434705097603219348966533984260051291994411842181885029066905357989058480767566659523767126170007116619022932804767690541606454883418330651462422900434429966640638532563755142178614984841982988170740012136672343254294093697825603329513627410125856622868472948474155239236297748949195923384185544749818125234862472987839880271313519225196877074041200912425389848429428576009556204239683466049901802206147824259054458313868172131565586540785756147678817004913941190134917690814591699661625263058210937059288284234109182386988794934436852040673138290586614307753774515723637873435102178528425488241900793295587426176918380801998262850987639234797644371729479424086227502668490834096602660026134272178517279191124653467446053488575580787474979296980005124876770460589984363451804390633344166583415401236124295068065766305003262526495627334778262272721890967290639951832290147786349708485551655215533253934801249907288076146832888609579525025104374039861577732411247388938541945744154456268654826923164963424228127244090518767629503135175908618526725683020930000307892239757034733039027549923410429058288223651187677933790342380422662865762668855885923143395667425899057355950985049579535632268670577566761282435606034521228756676764339323935607074676351878770113559896099941662992467593852523597602702784726604923117609904238828015587974674552196439159016591480646804505375078225355978924135847714303665760897198456210246665574427885745839976177829769067374298073838063349191983254231178719889722959482744824787566661534860394024793708961728864947459352904924379956322918059446564585325381746520227233645767939612981615086190955691831951237126245515857517749060051143894962029918341995673463027092416910478319400227975361616318802465950207519896872758397579682306929690839894128268266761469375258346602596473278645560178305062763284438287061923019675812916526370959660764731208593556283836453948945414629527876149207354770356332695825538571174432500885028094280919254783473728864364757375342013127624598224074340268862091257440681532264499552010465352275708214031407107008306911194798128746895890744613536706997294750696828084881448939436722043451498398020802416495677625044374377579859444099913495342761009051006130368552278662399252336105909894596682670755196640365563681501020993543120985565649938526127848701012621337395046660200734742175711181209338523772929387266111449637004124631010898000657604881340042109302874451844993727717917596806243851959515976421485120657543494218277130154537696205802808161231057528851779252513897223975559715389240989080908423177878994418759250489304160594882517721250052701891141085297988120315311284261443406816146050329277239048416753071865985924744084979869311480266421831191787942517423575621714686700831849995488010137715725762785054705770386887683310011035478509381745487916330623710634644282666003123526465003786314894084223254773386949846118214100382031091652053061256409319189839643513224741703163829369408957368473327172396431906905266991159942190589162920650440623538507758163704172727799354375054048590125900316822850621624191279418748204931646214503834680368967019121300586953810405825714575148390234353213105624627169891956044828052127705723673279562453849670232595680972748985533706925827208937432966577367018109672439706011529567627803946702372300628905863127896902596662382408148213510309931481350641764472542980705056164086123942694206504833746049149158091452488153898863698985833186219853615349658090648774626278417527999027021107899445374905765300933418164128260621841071480428528199877411736932865496873300778763779638422124408463202523822687985270795440986495730711988412324)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [291385954105731089848115713,3773394791769709966293831426567,2971186667866800910915966476812,2535609513438380717723344642573,84416120086088964778120943507185508882,25962128096456822802563097896198675,461842574390338157274931738,165508845664166816708965218421824561692,225993748123297664182642430146966757917,10385851605610567035968202602881567,304684285785520993186751008,85080734143383198392956350007671038506,85080896392756504340539633194451149372,10385851610444942238925406371914301,309521760167611957567562303,309522645521213707139392064,309522350535468914121024066,2535602259293131190792571593289,459410260377623521054335563,11107110618461406980922776284980715780295631442,1393962083753946954199307821581781676859989,20284846164652564932834603175617112,17039707665120274088873382851348301961787220572,309521759915375181712630368,19797969280835569518415182232167009,301050571432061099081245282,301049538324314381729178211,3723878398533872686337485447781,309522645737417289002295910,9024387428850178427128082408408835087739501991895963279983,3109815400085126236027799544432,3783299521305122741461758976645,295010370147117773816504969,9219996070721983798225603072662782355120187185826428494474,28883300214535330769677722660807307,19797969284462789789188843414659724,2198811232685460106325556404877,233349692191672781339009680,1339503611224640976504080513083081382503058,2436499347153718307328715694741,20365847024664450276893813787337369,914746799889189085788320324952079732974234,3892286588954501474704605455003,3852672507697369305907833479836,4040839403409636916887861600927,3852672517438259115103194718880,3892286598695391283899966694049,4050742913983030149891693355682,3931900670211633643501377430179,32129000735384866431295449568912036,117293000143173036007795390736507029612106801685157,502896506573474346670940203944431533044548187401167527,18243686595566799392792119281109381603924320936,914749458669699214114196137807873013064361,502894314320985675898584382754634147465663934210646700,111664239264854285348731183386030514863,1053652073079071069447459431092361664375051979073987248,914749459643373729428114477731924622385841,3921997162146781427337320997554,37340209683285479629493,33650770781168596034230,430406665797251917004546743,2208736510122649265711853347513,85080896392745624008163101531878466238,28558900526089675608296524681814720,7493709241166497477164406695743588637710951105,2139382853850607218198875579074,2228553225847157128277437031107,2466273990020326920764349260484,309522645683327902709424849,32210130306090624194549959415243475,2109665039205212408040506630878,170161711735153546822488282946143003360,309522645737393088470426345,1393966072005891241042884443167234886738668,27156904261108635738862,309522350427382523064328944,2921741598154763339183692063473,2218658173474928531198555988722,1285058431381535286321715261055730434974451,309522645611279106643567348,37192960000856573125366,302264663042668083249226487,10142324030199653918863712181592832,290176585582277488735953665,914734833104827846384630898353179348574979,308312833789489389597860621,37635645818847963882262,1881890116753464543982989550360,304682955638128525574447897,2228560480287986919146734953243,299838398426777032959730461,1034570063735885040519894489866705799750434,170161873984513550158314809981844857640,1393966070950968268045935008829224999199539,914738820788815203550691652900368301564725,18661698726688610635425005127279415,2535573237251068084749593453369,20203191565916973827344874234716996,20203191565915940755633550971380569,3050424501049752415786249102170,78929563700947155731267712567476210933800564433760,30992789678531565876379096182629217,1252388663348096800523136052688968752571235,291384330431837069465756516,1355806588373983868078873846835461120861034,309521760167611957566514027,3119749143987603480730615817068,204718312498084898100305887433579078516,1393958760278249887178221021078019966641014,3783299521305122723869572932472,1393966071437904593545115028827048378639230,37783526016212301489029,170161873984474864384387088469011473286,2535602251027890870691969639303,170161387127405333307216085940023075721,301053965632928879660016524,2535592584787088897419703755675,2535573237251068084749593453468,84045845298562189888819130682570909738448865993631,11419370059878176119613181171767721653783765920,37635303532075701674915,1393966071032097902831402616069931463353258,309522645521220304209159083,232138552528357799176184748,36749967916137334842285,309522645665370691153437614,2317695794468515452723488105392,309522645737428272843039665,299841940489869561345352626,28485069849815329579955,33208012896797813875636,308307963849053923833488309,305890112173789270858408886,20771653705709708188312407660307383,259946208121448173377921976,17363723554511601278219570327593913,170161874024146981902586506889259131834,301054999191141112865399739,461828407164722774384026556,170161873984536521077053061236541105085,309513494891216874286916542,1257880076069948437562737533887,162184477422205975480760238734799283136,3169263123504034425896656479169,15659832768614491373715712181019586,1881891329073755308344841184195,1393966071032206845183851085921427375006660,10385802025136883935279261779665861,10142205125085246017967721440158662,10142413177599551355144972179088327,10385831787685474004658636735685576,7302192384999163925776390898787273,10304702158946406058651975116923850,10142413171556249846133802480870347,10385851542738455350496855082738636,26043881727983312981501561618965453,421296977715868761097716429250863130444274149974248283530323043278,7493741915585124831840895984172037572926546895,691528878591938620259518656872487829775312,1125538955943208975303224281994992502348034689881809873,153551436710386915750323188,20771653702081896955120888212366325,2466261898843615275038140539895,90623806569192649568260448064889278152654113776633,3201807781793864327655241167797421465445247123023208746216631603843457049371550719]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 314290622112258342694340144442716573067341497220284633716806194772730394218939943735520111921208167411839509166130914776491092374404449241127643532347698773218519653251799404979221105962764087889687121996358785452042911280776390367139839648018577153654784474838633658121288662877234839462935525713471412727488695687231550939323142535768047320598325612615900957701931358244657389504335664263575050521369833305020387943532506334686294306661378365341647832166680105306869599854734008423959988285820651624010898005129198561278905076786632303338071861684396059169739906469919905044252210302976480225138775693444182506515710481074108263798890384846393410096179892180626593819827058082201046212839417930336068946307217693920405652672950401507271297656792199128074350553862936256830577518065751950978822679657328887354186870147962986311026549151716136902403627249759199964281923434089126570026195304368084394606479990317700387942273822311070929623419966707564812238316508242085814525200110347813933041117679637890801110275729361713728873040526553968744123788250133555807782266626925781638540033814026988456052989808425094498593043318555694901878906162393003272773593924831478155346307414465306702601935838743773913813185317480290719734060416583077952283524037814895682621639523147699447692251816073651215679451493541064954604549432081208131309089350545222046346302235798716705320995179500392695860033852360338569501084791911854584858840020645833089301185291279373420228372126246042194443083815301254544452434139427545164988659650408821215816848871701178359843848853386367854693109788162887645689516264103930415635789851758984969890462824299485239714430287589677490296889304491380487616156047269785099916509418177010714575290141807353861173857487756776712127931294920721882221958475771038384823456293501440831854906030145983503637155028184105563750041500579376876765667974518491498593998981982646088736427213498612317734261540137420534919024586978200565721681552925599538390127498421494652423631744512127483459604372951726524549188702982103487484595262610248225198755032702314993924153011473410280233573209471643673708323144076977199220531466966359168915437454948337777180981166200767897500113726925677955162415356722631497222042937610279219719950903385260939593192991588050790296655880027530131118046978228676369340988763000976714860356823712165402228340750215327322070780990256171372914143163889952636453946901411619175424912404419549405272821079924077930934762878757510817036445932034329818821315437397495060652049164858147149749767294083165721071729683633576066204808380111327195212347162795727214543605978397076349064506308863443115667071315510455935143200009718148863948092876606080718429626930341849068828726904585313104536105918112381163238824229729667200358518914206141844687567448587071958989996024681811164540024480794858869028372781726915786654422165088893255001298316941653244945579146094669937059261993895274771528478088089851276272163793250291104083240505102762550000086513664159714329326391488069139153380676958258837461639428044672692688019500192812412001397323622897120703826944172630976971889351997072890797955399196592346255125643415548887429582358414321096559528160151898785686363335723071343492469108806287414287299676738299051153670276082407950651866147605841636548005984188535149432939115079976358994089925675283981796457655322704081508032648392226035715551342258526731130516895305452332059861854727619146344354680419478068727950557344282564852510675463929304909049921013343043878615651738850740185774574768042258222703652680077010119282845563760746506067131885643123051997441671428445009284173736)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11240925980012366462478398950990405948238767139,1257893375286981864413713474596,1257893374253964196285978584104,1257893372925798622978890540074,960864256860510642330929247496545179493412313508291630,170161387157184809810473328887175849010,212686865177167964631703080961106027573,10884026937243897532069148304969246812118623291,170161873865671311404612835625621791809,914738824439837111184107400937478769812551,286550102550648480237823051,34156845569445014835367112732189773,1267801731894731082500184089682,299849024472097779045147732,301051014171944261736047702,11419337386787721897123791002406275648234726487,33060024428309432411225,20771713132868991068224963621430362,36602375751213432480859,7493665687683042392767060768374501249753752668,249905248999749882155722799963804705887,3109852884902137712962876286048,2198805188056506154966439502946,2535602251470612717463739016291,36749859820935689577574,299846662856510779992319081,151545622566535788097112253236117775466,170161873905285388971945809926000223340,217632033277260507711710317,1285060426521840917223159052494453521687666,3723878398533872721526152504436,3451250032710776444442714513935498070951113795116916164869714965964043,170161387176977343329204037735465362700,1393962083347793628182385701033436276598089,2535534551182010454859167212900,1393962083347763917621442851906838697616759,93546676338860328677726182914628288159052608054677,10142205174656370341023099225154967,10385851615281973592885236000531864,2515784337299044693651504768409,2535573241235889101223127459226,6228750383471605716834470579845225633617337831100668716451,259947093583189105867466148,13630789478013877315126746532685222,309521760131525973862294952,270825063785559854794876329,163514354633383330987262670050824365499,92816416446930751938432976441536384223780065781185,290170533932934933614175682,2129514395926921918788456293828,81756933848534357692519516704634185160,203120790380165410546001353,232135009168210984311367114,1306833179470006946115929158059786880951755,696981373372557189078478699465363457353165,1677063049808832362910771954400180547757530,6277847120229403797153162095206168045858319627847940187636,1822441189131085194763027260918,1822468997081375579634588558843,127330170293306598721877053401188268222541191695188620946151316173150901962357595159406079]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 413827809813845532263897565592762988464426966582989507318892447661912706396539790864753257304599583793525276747947979199158371423524489469049398653586090284454472491338132221061347925461292383024196230131007524704732675916954049213954704255798060963314719339721475159269522562499365374510209242286892027085037424226113042661002420854841142605742160070008778948105504258439208073774971249903739694727716653377359111753301798642820908182789650867690709656463469810519993007648036060070117506458408171812691529891327599273130051914436906610291824772319159768865004490095294851922844922456560821928097055748754773488466800576148008563589755231255774665103059469033031900989034453135495795182705538488754599372301623021367687291016467705653900106076265343925999703583340048704559083023267822288512242308253234195584368633355684643161739753829410847207934754983557131753391501758414118699668306051640613253631755540085595849496346936279792917971731763018950863877426793447011571613794812380380827795970134590352502045344473738064869169182224091672197380442578737259043126839802292481173716980131755914797698785495274058597706626992859808488208756163479018011201522244058944551325438016289851182960591856474114094411332179761178396548083670923407428861892076776805247656392705608428051576289057393842935823892429774126992081934367110154565137539708924182000100257201185003683534731664325569313816088304515258290649720029971218120133031237565340307533996241676700311884063619484117632942492818181810577456927765894240192478375424356341257695332501263502583712306075848216797577293128942824325183384438032253818574045939331614794857014705649082997582489895326689842270063561014736432582092716956673230897426012602352976964954918401158027577497888697522276497552838113039673165981395289385023532582677109384947629798463133653924030592194734503549873660986470491937524397188526628164675733742558028649487222344145653574198764632962178528585295682111331822618599598396652879482527863474850018328043607289608027634440208900050971591394371668091192341264584676250061177497825305009237442095921120602233332835203112925812883249802567740278177508842532987715249904171737204017319719626826885201933250278824727158894823473293854546300985384474974001087360628789580843674886425562839203116681181641087845879096155422842818441012542988034127346667008154632038721465346747471904591605003409858014018719900801756121346156579555577466427830986360679489666361112887523480135775576931067833984018883675354936686233626522035746729368964681689739154780004284247596479094964597863751607530995306399947973786109525897967127907363102607267528149585823969095658946990489366547754342283823319974327459763507310436301974425577108281506479421342075708136517771512599807819763035994905442739700106496984123767289359336569746853790986699791117651390823452022720892632352124221268185800843892127718052520091532042483918591820299701947570980317876932673827654466917081242646269437962836969862457603612707184324002709708048104423096024232592438717797932893041804155116010795577764152797103843494384528296)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [83085918475215905487503445102160291509,7493540445160713799436724301084631473301104316,2525695110135119783458046682814,1238062155109366094078000539327,1393966071680818090246857992141511545071313,20203617475326897377956381836191514,36602664190497867605823,2535592580064181918811824891712,1257898212318335824243342092137,204710523389291458094909532870942697323,766316834682181986633847767600477958546816503219759010,61387797015938465480965807025547766553805410412452,29856974723800339592255804840257449,421299188506213939681085516284185900781924044910571073556085745640,3451282952242929113796106448272279679069991628659231578146013231458303]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 13085560856912869866831264797525640922349967382670249668373249664852586075144866810217730008122397409487632114287548266206052255534286180981355036552992265560998407365453970970910233539881708644200545539452750741995233609213014916755970955079124876098076253421473083732220924123956121805531165232637934893382500449340384388411182864829122620481544990588217826294039999082484728838671358447304927931524111897169779711240889288571954392352229078793954525860606916052739524949206611212489512191597736119827020456292553815017835438076143601548573098656004697534864754603204653531839149346511427180939302220215491208448801897202178206674645457819909010641872226390211806847350999787176795565767536290813024743045793669003237854110681917695102981143083617601162612793644786199782902458128879683155671111236410542725854696864886854820588682583693575733831456980580211171737950796576310288709576181516773788940175141628170879951713434433114985622001205043684287240477323109279940192137350266046944720353080622413886912138222168249164960029915042189075832700282271936433232748425755922331537134249496919084743183445230440446439025455163895836830942198711170468578606264847238401867379843161774928412733519165418015893413778895141535275477483905396988884090070127191898635686227228534146815244739298745543796864037247979709210756550130001649082898681830377881745240234409864323771380163704838155261108617390998188206646270160344817866439260604877823307253917557173326258204808783005151571645670914591408345621652005109964717874437678213857202357497131997795069058172158080728656089049598218350995410047336967230143032990118636790157612667710961532203871541633963326186991275676633811929510446314031069697296662802144540526106317367424348082984420487350280720416811474015835029468008396850718493729947212586444911586023290306281345814847489503403337329026909947350577827609178670952405723952006106394136827431236665824575479885717852697596212422882482901890385421700846421724119500214177942917607614202160711541756933877508350156782295734806456625507391649616297737192919013733462451322899153971926456879944794615751187695865310649696411349508637724517662311691743887342986780383126498827019055816328358261573022160423973045575046527516386019350993475079841430076622227650309227289372976929535108890312299321825496661970683986169153110299299116472542636378309565275819627925780055905682027577203787188594741328977454320183281977119551950945006962267926758944264635671938431521455057571533211288276084969910042582280588081850104740106391406110867268204519023993999142368351734049068904862188010286541912011201628672185470249469121432606332393941571406218678722499578703403721961756196848896287596202442266357992227044598159484464610181692164994618520439384602965820570479024644865046516205892112593216466298780878392440552863744883582097360485237717147336524202684084602422332)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3783299521305122776650426034189,33507798548936882687172607150041108,309522645683363088960825366,12133042793893494673844923473066356216504133655,170161874024088945641483228468768188445,84415389364680805607074517873792264227,37634672962157171812396,222469359995293901565765677,93544535483664793290264620058677802640658033551408,2030458638093624928917679941683,307104350853815922052737078,10304662521888474695974738365687865,77104392404992857814493172601720219706,309522350535468910897965117,25475964284228668315058909844973630,2139403409131369572242070612031,2386991415808124235677608486977,305893801810869588326656066,299847254161127448518895684,2535607095586795555852462762054,11419370061206917406922475192774872848890341447,2377115707429276911177456429128,156867484299469968617625568094744488010,276877220794718876200478795,297423793991242609478182988,696981373615817341632513648589788972853328,379619974628471217819822161,85080734143383199721626390246577940567,2047347418577496177410013833326671870896217,308310325320554328553400411,29856974723799454148540266781780061,2139352630262322930508833761381,270825063190952745406736486,19960278077684647973476277436033127,309522645737386494085802089,2139393737577238715814478751854,2535592584787088871020418607215,279289906697023172663289969,3109856503562993133414639052915,309518217960358054099691638,2535607091896960308352077572215,2505867516734332337680407636088,2535607091896960275367265740922,2535607091896852204368834635899,30587131575676250542982675743877272,20771693316163154681712055216023705,301058541002038669656860827,85080734143412216007620734373381941407,696981373615926283982157780998709385898144,2060145019929785963570591344801,309521760077513567076329635,33832327020622881016240913838123172,3763488853013203726672420579496,19960000754931576289883107172821164,11419370053894864920086342922225339546956212397,85080734143383199721572292067951683758,85080896155065975120181635654026569905,2416735833167969238120587765941,379621450331966111025309881,696982703574049205384822085774369082190016,30830530401702795198710924717500610,25962682755250377431154673724074179,83086567542028948170751430060726692040,24989077562166415892116873770608847,3109852876785516261938224769233,2307771719463964031825582893266,37192960029470448068819,304684728561435147316406484,290170534095339431124183253,33650104151658129172694,217631442927400348351375575,34535655966782994688216,27451890063096927398105,34535655960183509002458,290170534095326230542199003,232139881090491989481662684,304677644146914154834733277,475132640253235043298846948,470296936974776526600022245,494475453367069110094145766,479968343531693559997671655,37192960029468032149736,61388733712582317708855005364310489873602073667817,111662453838325186633113115182850812141,35422018535405177448686,3931900672130203148748774353135,111662454155253553611341235466000836848,10973262587139491819096032550291913697477961973,404842535946043484620952149593732591254349836940252906197464918262,111661966931741680466873888959128283383,27451890063097732704504,304684285785520993182591225,1125538955943208975303062141538645805332286817480517890,2466273990020272877568820816131,696969406425897053925368457537443566364933,3109777922941762106782305298694,2535592584786602442682270525703,13630888574881387629948059094624522,13630789516704225927292148277979403,111663752279013594183406598375925229836,473923715550627485418006798,479968344648700631291537679,489639751205617664689187089,493266528736527943417997586,470296938163849989098580243,475132641442308505797404948,3921997160081160453030136785173,9612937585881814501907884798376034389366322904086359189783,13630829135621776633729820454431000,7493709241166497348372700624797383565489875226,111664969342447779731961811060960962844,14317993176885107790378845383955038328838727966,15700639383182988605610421763246680255092500768,13630829150130953333196330930284833,478759419207366377093736738,16949481114301676968006469398204439206362753319,111663427859507233471161426821830027561,914763417429824792857406916247177575442732,16771837412464752425301436811286670034275707182,111664239264854285348659116995899566383,111662454066129125075743457971095611696,111664320344970261942849468713617598769,111662454066114617965908082420999137587,117293000143170379499113214470533063166532932217141,111665293811454818530733936573678594359,210377886208024209373014328,232139438260286119052847417,152215023827184312238058231641702213946,30830530399284500837718460707809595,287758586387105632583100732,914762087877241142937025050585854122273085,297424236713100378507422014,111663427819896780467443807188530506047,111664239264854285791380974764928805186,2535609513881012512298602768708,2535607095586705483859915352389,696978715159895061379691312425173833918794,3109834742898240070094595467596,309513494891214673652787533,10385792149422749001145461331372370,1257883702847407281449993218390,46493614576192360084941048213787120011756775424761847147540823975022864727,137388647656470295760506162023930515139329158949212,421287135146778908258530053242885959008434029741599524224733817299,301057655846588688633407957,170161387127416214229888441160540891606,2387025271191850134064002116056,1312286338945485643501701921198131320728033,1393961414028029089442421518949785808415207,170161305423343394707326845574922381800,24340129586531653062113214096353769,3050356800613450082207563688427,2099763938070932324591596906988,295012731564574978445978093,212686865038518680231668419382079171054,14317993181539353075108843284570720376313391599,1065687540891195714077137830157348752961709396235790840,2535602258554342601146195552762,111663752140343758044618678271417133564,20284846141689616052819865597848061,1355841152358514652946636739314292076194303]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 18475120566676052535552270595824417136095364716197221708191437843329197026883208663623453628648714728769775353608503636341313614904495643371658246119057191522158706308445793097392917031287770485791173405360140914055811844254941452324996348879847866425481088095632321173350296523406630794145368983733483526080001193143069351810725586164570760504490422167975023484867305923113514631766683537580522696184256983860239894487735877458118876175841875071273190465613106823711089903760195784464644688621002645423817791123341367425930411048562793208385233138125655942156178073837316475483119201174249853278284516757346535983730841212663763345693731937391090251297203091149228468207019334080517724949140385111069440238518811252914812298616911594670993218792954989426698622170845676672021149591737329228467108925963628997334163590784648345523275544290316674845684014471823851496544742517830134778790310212264500609260389928979388678604400675075736351172753396164376791383431752452385484675278232069296566292885353788186932090263169127678379830535480197756109423089593703357000762797984318536090654699113466095292012252536705224214651376294949337849577493735216095686446455747801335284715962706032274341539562488296642152032620500299150801401399101119187907260612843794169322886596169207595239434239489061422991911292524853535326002220397325186522172828725381618476973788531795733509968833555008743795523808127605709692436473874902033265093958078852997076205886795529418871949933851921360250698627719351964023171170318425260637964340078099146902301715556194056563694654890621729933235053523648220266857306843064627482506544893507287204343508000089356314108217023398766493129521436005489767304175213247142778305668813429594927771796730511322946844895545148380474145104014693725504828357319377471437658753887033966570108598328646132753192476836540266974710942650179463609591578203230854493955667751279805369418210555570206855712194067814903418618473854354363561538451464073660248781959877381346293481001530245414152639163635568572760537200310917811021021742583179194785083840180715695317015330127441295642962378430978504796028344310548238235393124406894863743291499010562836164337631916973922943910536293310240144443630148479350259818152566753777624175939722479256796612250794855050904186616322962435704619798802769786185222756906199644643299491937441892784007227625386649719234797530867888777089926889223098365596376869532295289584586315077652511418725171176939364082233449429062425828775953526018294978398735267035617468159861153349604830834435813547037442805523604631350541726898725145492502317371128799305238486191158376102137417934674180508398816405988726651787868660497984149219494291429004016409505772956815423301589201562431236440965318044425733752813907395088671271402801548683491220244982482242862937456949798354494996052144954660226085187126225534167616197641761399258605640723249046882199828004080194822771479196665132774673660546170191803272545456223457894000214487304808000295279656052045244247680620885301967154335613915209486852184509998325546490981786207395330040874099322469228794933690293316999450651498211123070775333125585513736653729497512932624563078285877169489877148369810972694345220104311051947892994638863914267236177301516312288597631950944226437169496013470693902457309442561600680971595172396659610577151325267340740781881971955836993655807422734695775061546175931851719260655463828291225042002163060810334253141252268213920627509987340512621558962048299442872944403765766716892146998032056913349573250501759494968118223086160515598510772251159101568553072263733153)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2535592586705766480248910162447,4576211408288328209,170161387127454904431178875342951819799,309522645665364093011077679,2535592584787070889605378648625,2436557382677474330521583987258,297422908529495077502528128,2074512854372488488235993495880485818739330,37783454024602115386034,170161387127416214230014561741316565693,2139382857244862179753859852998,93547211872541088756557852797035633027360190900949,148887166872071566665293670424151075542,270824178864266266725853912,291380788044465580995554009,3783299521305050683868794792666,297431321127621364546644700,24339961177118580614623372737948381,105021344610109529284384611768929823454,93547479546857567524520502967971803475062990056162,2535573241531181136991503690468,2495965203722267102268659870441,36749391376205698673387,2466261898843615275029819042540,2387027691404276312182170594029,309522645737445873887750894,170161873984474864384369074070501993199,276876482852898336198142704,276876482906941517497281265,301058836402119036642306802,170161387127412587452429597273016773363,4090307440055771812398194141940,2971207224918288568648252926710,25962742157029449979542805238557431,9168649467737186072363105460235002,10304612958345951031786379854621435,85079273245348761317871070309357366012,85080409565416877609771543265702488829,137394892082911251868049577824541670222937361001214,93547479535963214059711523577446018853749308795655,156867727846904408840717657774124083977,25962752021863399948954746429090571,19473371479665468778606130571258640,680641837828663489052670360903226650929938,680641837260637130753822843051913214602003,3050430545678850488929169845021,153552027870888401300794142,170161873984532892823584455688501603110,111663752279013594183442653564981816104,28272101057514805498124087206515245338784740110297563831333131618087643947,26043228021892487421968038851881773,2525666087502454565110855281455,10304583255039596334212659381971765,70709393678574596999110574699817779894818044270688682708708151,7493741904950570570066446677577865517589310288,309521759789248006552529746,20771713137714434443760168842046299,309522645737417285779237724,309521759915375184396987230,10304662511008142319449672326228831,1393956765706000319089577135077272340147044,13630888582135385269493603172100965,19554560545250427179406597511457638,309518217960325056939207527,73927781817140661808843170131221896592254237865013519802444648,3783299521305122719464814521194,20771653708129330714983746105256813,309522645683327904588475246,170161387176930189171688992230809021297,2109652950389792153916683856754,19311171596153290128352622249683829,309521760077478384851757943,33945864616756353706874,203120789515474282090867579,309520579377813059704204157,1306842482686674560739539740471879649373056,36750364191111018458036,921953237045254229053586425873053388337469466416917467,36454369571818324634590,6277841113823183662619834940656415761307928331603603106815]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1254818577123638595060485988444120916261076976266001112089188106050115027960755838998632867263905121205538027674574926567490309035579041018285149710674914618612360284142997186286835777637231504332602477673730896496818656655341266203513741811350500495805733923683544445637302789817538956177029955705719771641050883569259766741828022772271842351810039946262731048436515541077757011986102673209465330869928628557877456427317343245135410304138754774318900379813939619848359668770229340765478679823695458622211909834305445079508645063384111886351034571675790551263772557158147247197373247399102316842921275670917130878621034187701591350962540067742525815800963258653087079601164088451595257686156659637519220125923721438482535720143028819128152276638257711339404882460580317123772743747163139984906064893187958883984130265456307356297126481620241954573955138160535817632422306384529061305104468898078527580178239554267505527565072871308894830574104797504560909274482462099759802185902635391727012202645410599860213498255050211527785014255752739043054418588302160547055906285446082248108181388709990433354332353424111113646374167773186429355066960027318187371110742711354750564317921246751266939847129720494667773486067997521661863587856441453629996082547216832817303385204785154410507586063788143915326075074980330236204559192716227912629133133167694501910043440058613323374351947161020574587886667801840214935054793937703316596129533478682752421615017631057417770531575277843617602573553146626954118088594269388023119942450758074973756774781835461800088760117172282981055946113767741884906077736125101369589142510326929937712340141988803606204171051713210654005056916247873815334098960042087119122305980103368291713920991250123545918058215903068714662460146456520910798950463721698243551277767522944642604721833444071881823415482384734934675360624389565942312407075737877689407276010984706718411360896491506390990413913077501984312848844808873631845517486706665385456262018695023398504751129629318312234846043941899304437819033468514759182247371336414597829194764809052453001523898853316813535142231359433836356168914353595669695876591099238608081605205755467802914163237677686952425032998067634300574741217366589740790728967788572805378265180911017000399325035320761696109354059632138410907748656265441993871562736894011554294018770414657204494007512657264315960233659826520772868265338000438833395246701593997938094296481089122089849499480989044598619020142481292678629072247317278746240613787817753882328414896935751380142796596099841464894901534597345214404053146114357925062417866773627700542833899825615877260715132782464517330872207379667356089999647508786718478240074483397357124727900776530023385741324570043344671166924487346676235196992722138400993183455021889825526929597265298431467780026421096847268488350562371112407447311212666031112444118887284218407491914676375754738374220925074833632780443453879251095629752765439341052452654583508787076807432922539543917993882851959359228002937417639629866234705064232802293489221428200268694458723722069068967184963486410926303878260461245084777717220207862890333683452540254774505511473267847278356496883691920958779054868559081954995634526)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1257893374844260006644684336134,421287135146778903873623716924303825041849581533772483413536812144,939912166756045414244212100470061198853960936875764855,305893801954967172131597438,766338026589744099440897819904340543454960328354573440,28272101057514805498124087206515234447090299140939413666096485923612830864,309521760077504773130824849,6277841113823183662619834940656430267532211887631055465649,3050435381382128947448821460146,34536232493505190309046,766340221563206829940380081576651560413579825017793724,20771653705711035615192017739721921,20771693319792145966167121294961858,3169280050826692269940902636740,305895277352188710889991366,305892768648958714129427657,170161711735163218524571407543967165642,301058098604442265301822667,305893211515041625350089932,2317690958323325808568800914637,10385831735697826784412456428416207,309522645683363088961088720,170161387157184810844229622547298397394,309522645683385090199989460,25962128094038380723412692691299541,2535592584787124941598073859287,7493507765422902514799670151600979930830220504,41525139010389254001548705459561130247310268813508828511861121748067036383,2317700629729882789376825765091,2971186667128732985179490135268,2505873561068372577628196187366,27499873920593741338958226601251227331477313585539177319634689354988662020,3109815400085126236027799710983,7356481485720707168132987560982390898562482634639224155401,301056475002731203686313227,308312981543599166561529100,7871399987449995438720296549198179614978161972259471174936,253228319048638126180440218127293558046,93547479535959890665173778931259829781224976821535,1214273717129994324114192193301657101282592,20771653708129330769009348372999459,5675490060570356455681280299534560548634721321352997061371693974695207,6277667509716434834504480912203002274412430893306564848978,20203726411631174452468219689315669,442485446296811936375319894,301056917940763953852591464,210377887072715337828150635,51426750328292212436208066222026048674848134825949715416493420,301056475002632243613281645,2535607094258197599580035001711,170161387176995478250344712985709391216,20771653702081897495618814194494838,307100218566832089459207546,138850149277464321347359391182377375943765817306494,138255939232536870584416698647663914368,19554471391804572695708851207875972,35421946477810069810566,37192094951266923752840,1393962083753946955408824675698272642542985,270832296386511996796022154,83313086732183045160963891954290903863810086022539,2278081712621916160096487091596,291386101679666075253616014,1393956766030548583309242237212172351712659,32470161148235592412565,309522645683349901532933526,20771653708128592628968841909906841,282921849910707452722294171,20771653687573016412462645140270494,20771653687574787299893721257225633,20771653687570064753233877141826980,20771653709336484908462598176124325,85080734143383199721572292067683249574,297423793991242603572080039,301056475146855187855191464,170161873994423121152534274659233050025,170161873994417072833907209801005542826,142243623358560248810873879190975032747,19148892559436278196847410905623982,20041288866599567157721070138830255,257525994920620128942173617,502896873064084296130216545992181108421783234670767549,81091670744159159619976816494625861057,85080734004695224972547160525899836868,3050424504739119251528302046662,2832481768008691151386056273352,27009258270715322576330,4119725192348570301948671635667770800603336030606289284575,1663987281954195746631772810720,142243623358560248810873894585479998945,111662697227240430453158202549866245602,19148862835576412651540199165406691,33748837842513732210449875068475714656567963195840247190302202,276876482798848541182438907,14318407036684603828876869458523040495712251391]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3363710411742390070625969659791570122255994693135267958790236287272449542414143452757591433795956013476980707941014769582936511825359220423111365318228324447863487667069762494537567167999414218418808863265884430044473770815231546077491541148818012021753431868976376085282977418317352256203321306038677110808978369713444156260664791054214361329938902947661333183463774922441545835044159494932897986415405171500351855811500174798470461594945773449632517407678898806871473652268091792691901385399480967110340920233773556897012009301202440402418208190609720837833839612999812357183648280236276660906242406851396002312020100920176666484765794094484773439086323967517163789404353779920615071700097680253067231921388294599791799865365343526416410383667145696903612484440941859920194188726386894857169896303910876159511840073129417310458558020789737212480440421935015162703667667817668200362357394197968665621988351339308436420400060932122318689067679050921042680644281223812565465716036159995000597755447833907855008387149660457787255194437374658342279488647167603532420199484334873759010932443067884325424139859599020479734602325926350026368436101418186253259744889383653839624445991454242681538184265795021492569056481981459614771568280184733669814020835702079578436894678132289789067909434374725993456700987708232148903705810329844887823972742495367936980483751313565092775711396315536455385762273219784819363987951386644567984422999522572658323970466009970197024435735173636236609902486116952304289353193738747195451896740210311258540308920195735175057381978750935573361073754112868410669476244917913063232437228153933318312268947077431267183277258398834704940017609835594091460295819266170992393402100674869432787925866492971636077900662467826294779909941369155656741645757609142131368849170156484830421852990326966767286829057607035467875513331747071305167035472151257823099004697145443193460574179052311826285902958362695572863905749724791425384537676850593513594477993001429521612731068608887620824125070480963541768282822227053937406784575635150601950932430271601115963024680477422274799633893887531206273635948299563768116091954649436275275147076744537726197743440813073807821133891053503422937262704584605278592339502561359798027119620233208764129552767801595122015698862434206983471560655305043592880517212286979608641125282966712733652504623992945777898059844295376280473992960001766580618331917092738810530625251221511611121990080997767760184677045535789217175830723369387068982663754963526429615583667898647729638772279876948593927275278600549675664104874467788504732363086076348741195028884248818157851976148092206680743145862174719114511948215024187804756329981274202137849641793583748900466469981721375466922156808329476079148409864531850395271608366332387056196466718681681204770257815198379139419080099840042625565211603582796192171546537756353593296957208208460278962576072962420219469569903663711394578062445276249238690920020616318823253869269637751074568861054637603051320524049267859471911723628232290407572353100916977543475088859441320144353423842567804101358354447083269452710137596303715145161272672576327840926568424234481224382)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20528284579370858365524940661468676,203123447504174285474508293,170161711725250025770551749556055584264,93547479546857567037742667644628434841812260367885,118395950399195983826317429840086650120174567566867,152877447324839575794104335670533434903,162184477570773288781391454091856850457,93547211589422171145243251190060763199623289646619,30830530399284500495442688662482460,2466267943767645179538373357087,421300193136721764833938548273749176601098790065257695246097329697,2535602258554342601150491012660,11419353720341902069098750692596142141219286607,20771653705711036353817545027104414,682500807402089648783005877652406371729160726452678317,6277847119135150946104483451794903789340619656622001893239,6277847119135150946104483451864241734594557148396596244350,51428123599956254282385916457168623074931769793045314050731942,1393966071437904593544082011158920643751847,25962128094038380723412692422668201,210377887631161691622092729,51428123599956254282385916457168623074931769847106103107923961,3451282952444654674587515430790676248131234943968234709159482753855487]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1999073071450864499248550781790899108375137002827284908077348436731405014318324245113195838642691484033304889721875752466442088291700332318177863011803062399398068414847446450393084898599263230229317378099009528111115092425010207958780934200266241069355002045485423545674536290483183322802527158459616235939251024634944244355749417489801802220847894961909061979376766434805625099840247424402910437552536056653286117787885736930373356076643981586151604263948503911708702533252390967307786646338522847022989234869245720667185178154668736879858490275232770986100343694278421774192367840828631877579016029853150348493192449875515140542975513799212442283257543309926946144645035997620153808052665485316295753820960308167102134566579208366196637724308410658474561853893135857452852018470110203859689359284397672872461860641825035523775969483062938556942148575864909331272448661999507684164892851550827555660157595087397234708462610684753547544469949064035903517704559236028602645689480382763675579405149346902856545577122063806307184602219754182701801052442775395814773382076593736778083672333749691993772415660441447009368253622920493329144849263921441676074575787957122239484937846777951629391698739007608866308360227289460887455931377792598826592458731720852918534422567164413867157571896964377432622069092981549403611920189509446363062272347329792370397564797156739122409363749313146004981808434525313470970960054631470870661978226520589115938175315140233112883614641335746530153410071482737129757536404791728491618213262602795620894059807614578562584132961876573899679493460201031803020392322859891932041765968724772676106343251243062271528119618243604466458722009552238332905459523192573990192193891896675769388977808802206671276583329517222588189046932496415478260560657452394519912275162731614935520672169933571315714739247632929771285842211469756410562059932567330856388357573613739463918062522523173263956146213150720780564718114051983850074812102726260322991296343271894701914206607268063915978727601296051193489922799692001174680441410754597354925371223674134863617527663295987751279770410866012436700144385722376207776350166377450722763911064844398653194540413750940965025045257042975937099654567953615435462374685632018506413568765236227622696310627587572553753892610157747563603016526291870063171635814843942656098990427510159756310487184815363847344645560009622818177542521447097644935130679009333360165515721793927407797191932846341925713835636490614503027843476858452979505089470934759669185111528368788865756899757983735368894064114772420718873365539740731810963064556001499837095207552432692301550272057480537128876806780370679792050588119558076080435046821068671875600982947731731331884590183362981007440710584248628091852769674719963260571564255519632930201153862844478787230986508967236860260586244095610998497672639161550285109701545445412643982486235600397480652270225020403034324722005645843813926907397561257946)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [25680714168521618993203,3763492480381408793662777602101,309522645737428285728436283,282921259470781905940787260,204718312498084897657529979871951630399,83313354901946661264692776948804760178242689970242,2416744297419774144188091249034,2109704938332592719011907383691,170161873905260001530004138482719797647,2535573241531253212178801406352,2535602259293131190784249082257,170161711735163219262189078867332051346,696981373615975814883241521659121436209555,421299789857446214330966258405643191656782114437078522794905711001,2198811231504868485607339897243,170161873905299901394713714473835966876,162184396312374597518346098795896648094,304677201370999965267440031,308312834077754950122189217,1393966071437746086441955287246466360553890,304677201370747074371826083,170161387176978552846058154226431046052,1355837829613103192037472309521716237054384,132938216032259358608152706859912147379,20771713132875779686249858614964660,165507466361258009233949879826811990456,1355837163701031084945828950485562014577083,766338757518985062029273139310571563863112706268869052,257525994920628925035196861,61388778450205602554958028522312249198171047342526,2525699944805182400079638376895,76740609689152123325471802795590190021370076380908698570338754,2535609512109836820040680780228,272039156062703967096025541,20771713137711483451064134688584134,37192905966452840247751,304684285785468187633430984,232139881090491981160165833,36602538098514862846410,281713662087026933195387339,2218641246004390487578870297036,232139880982352813545140685,20771544752475598581801618116981198,20771544757314843635122287049716175,20771544757311301860260134815805904,20771524945434970015717219730993617,20771544757314844211583039353139666,233348806928121008575754707,301056917940662783750451668,308311357329288577345139157,308311358410152487914058198,308311358338094893876130263,281713809678923537602327000,305893211082586094927360473,305893211514931659154928090,281713514026615199984005595,252695752581001947557147100,272039155990646373058097629,766338758946232754735233020368857533312607842651615710,272039155396120644710314463,233348806801969641474503136,20690395310649797015925541368508897,20771713132876665075889200763777506,20284766925617834895388763758014947,19960248367123704854113895973138916,20528096412485771566639798426022373,18256080225828098485423860411019750,37192905946661630947815,18499627597392076362058237536121320,2525681811507283158898752893417,20771713111114525105717535629914602,299847253152285948957176299,299848877636891670451106284,20771713132875779524087271648408045,1219707598580693860304878230722588162929134,19148862845247819802941181348033007,170161874024140930927484197805933998576,20771653708127116943450941269750257,20771713137704694238597076646900210,37192671561571064394227,20771653708127116366990188966326772,20771713100226813112802274044031477,170159439808144518242307297427051524598,1393966070626132789646864592740314500051447,170161386622324586729485711073074229752,232138551825778662972862969,11419370061206673899126298285594565474402972154,20771713103853590571646161568150011,2287990063621260711210505220604,170159439808130006262387355836394779133,1393964740505938745001002804637340838146558,404841933246137301007928614355601450790013921389560440541108515327]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 477237532452214679960667813331566877204065847323285459523422508315347468984823873355230962989337292148973440144066407036348629312813764721710764305588492810129737824789787590859376007135930938958537840757162543932210718485606986273495977336301448774323808192022092911895507830286254445641019580096870714214101582776974337686255390664000372504521744059657827674070939826104389572133376137651401048336063015710820729941482924126564382561452750198087387112978193134432858493477570362056073641730001795732752493015537165095331198586418993653232995516512837994093173139079732282844698758755411883073140735526944801513802041992871219290541500953886677113653153533935536188776875315218291719191922189159350755565395804293220966619576653489289722097660499356533434347936171182878741084458195347319398892497347328444111324830423472814938121879130134702288155552251526933783510171109251710613590451080984678939178269451907551462163887977918744104047481921639851592815696670313169559831431187063841136759622728856139621204282949932316535729795817075815283842960182795262773499674445025455877111391327046505573438053668177119712476109673029597927806617730169268246228820704528453628527881744078616176790462135319624279917118480769456012261687718825212568388939211673369728521725235091706700790604860209345932383164566526700590936810163017323993639142496989234930649364369421922283301456541491741223070918808048379650031194095509342940136333873738391865679481702868886556190892398639263441684993488423355298895228738725541433663794912925580094327534071397017595914369129622448956451068922512905401894614600088405083268005927311349307509075354259079370278014991425349878414593317580464132041057219280041292081493098525258419386695400389984264750179986663859080412882849326746235095158485665141115968144678962904240888623528816129649437290089207992160423170215102901060957014380607673408298501686316992193513565012094518026943809655527632962369920450010646652743778296643039968827227527065580426459293589195924196634996874741925343643723356284750209876220619494008911215415982847632022922158107829752464804357255488535558304997503052644971582337297498536608128032713368949316118449911709401121310981467323602386542074383192465233220290088735453445118308150462957300769274774050203418591742299838272033086101490779546410657282306214572692977482793751088069910288505624100757579432241029472155906840650418664105813200152454051754631708955809082147424611440013548955247679172532513716231303480093336839311412173814487999458598093355324340473746360785483035994075647760319809277610637786831867429093497364002618569684877273267888111567293402907035536617531161267980277941625620485561446234886091079043299617903474174652799642448645888942374143652841058806343542413987802912235832242382371448304995960247343722183909875617234012447929108536045604421698419184953709422755058717313494970144257700505241836174957508241620865647370620118468818481177223600388225454528775003282972177577332528618604166860814181049084319034661203681656112155938790103117627574267546765198516321875648887279134786070431765734189181766289005820273610305477326802951542470471066968728002618971044394668155248934396795710786251151207332479597617973202609)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2218655755032849376381345477120,170159439540713198145153936448849981953,1742361375101885261485782379882252998783492,170159439798244619835272414693069959685,170161874024132473168987253292534084102,20771713129249887617045313239659015,16308790640513947263479769097056776,18499667229615485884592015654793738,305893211316773275550626315,20771693319790375024679627055870477,18986494609136768790096069317112334,766340221563206821964687578399090461022318379293487631,93547479546857566875384350775682618112259776590352,170159439827960016481472057401385693713,1295922874538893641164783074424582957347346,286549217611318491344024083,301056917670446806108221973,11419353714359808091438235205595405107770700310,170161711735163216163099935720913252889,170161873865676141942352573737083351578,170161873984462772912275375559491727899,170161873746816970995601926929207538212,20771693327044077426245814973641327,170161387176995477807532693064179266162,20771713053077672967957051801350772,288967659726609860668207755,11419370057219071041445024122351775502151463568,20771544752475155859943849087742610,281713514260802380607271572,1393966072005901163907044857711622704345842,766340949593018761246734227274015420753965379510088527,1393964742534358035231750112618714414461777,3451292822056298863819201045639810871239995973577338744333185334916068,28272990798286003834997790985303022791909957867906415020465511581210653677,170161873786392367659794342484091614202,51428270572847120662417249831091056945381355434753600108377087]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 855672913875997629669182757985386060548368326534597682721990458361970829882393412001704693430161455946229600763065223718028538728041884800472405164583713286831445994631787314643971924351848412765614112271469214446679203630323598662926898375135778219436705792996212643050891592510558370599684142324789094273802132309899630511733724438719608923128880314688717595597419204895281501519117037934878659301990531285545509889116516254234384692486857388198726627878706252792998412883688583023080065555396976443280870451786226464361310568132260512015457528096974131120125360375844114320888851393757253496447473386716353057661093412497104776477280379770896365240903057334920157596965424097882701558889299708652040697925059367238194711709473537691303558496559102069602962873025057401486378281842443132873124900354588381710391706013508839525585334480687250600623646987183399763928571934739586267832068836437683268417106028357767576295635841211568570556972600313050748250594937389392289591610868181797077633925690477185395872726297833411480997980409184945953672368044412262611344916491765119477171938384716190216564893873164851572829800125422912609410878071619732155131373155008654805698928315685285133864161793399174159255059803731352826206634033103072670122850608177000621488515653157802726184912624390509928389858025629311108665198447411838734200958465226945892963948377841011380196221556951284475730827235629176130590106278851939884496416386903611624937779600201394256586308604226209293006808090898227243487305051911067662053666146175476921722156802648666998796660475168225363179748609663675625819292981128464390918424801829236904276422030898001839627733619081223405604188948285212378734786953918161924626900782051669053562794786094160820990050768949118227398533523950782202870208499612040868552796888234781933992830702848235464644732905463311069757144640619048789955059281596685321541178055535277212725631057282038072934503369267343249057006271347077036636296273380785094475596350592441249160899383907147952346228852145672520057900003086930930556560226370582463838133946448409473288518985533319095119992900340656767008553977170777230516441163288338815557010883898488711567020531343472888318017496962515721937820959011075907138708460020594619870406851617811234530408740877758831076105554241086417124225200720546830859732344184848752891760911523169157028651568841531789953819559315079372438011878215376404439490889881068215587669695779516813382607689157129666669654381530563136220486227242806983449257127924180046565463755859829733261927598268064897339428785822063643865764006842046456144232338233322475705270053364497492829160552445989876333662699026856999104054664851323551264639464851723973060078800920221991583900683826801072538913394047343855504941479108041703203438192607956750426189132952356458099313423364243033488451917188433663668560941777736117376610556276719786608257947215990444063298643934981398596773343829455570279730660298423044196431198947168224464974799344074137015066914)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [305894244352561382026786264,766340949593018761246734227274013059570723944687482358,93547479198366548003751736727783824520163588584953,170161874024127635694821357102648538622,1393964742534457086152552163710963268466175]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 470521928466186972838810338014184337996360808954842119885852886641013807528317702576351049536869642436547802832503395874175085735411900512204055211676623263883471596563300284644227223778484288990592438023363967196746351522306816310292764133098122670033599054065979562366859934072956642081698938007028849420712013097404527477915169927720757780822266799545027034908624265074494541143388561500831091143783439973445214755952230307289749999906000491239978823451220698859928686965483804632931538344140581547574644986550346246999505259587761250924188161263997572695719766525838357812080420946009054250758209797406927036965871443590076848757767707133963586120954492907779287281402030624462974672546812868458348032573313043587800294067728257260074937730345639086656306914716495306598887943124950020992157702504938314233548335151012162958658140234146062514043859149499683953200915968533288439138123190921485736601313243611319107057712167644232563204358787189733281633548011379969887609722047885232265040728517894408336847217776709531689103445329908526004212589548332376774214796334468668817485170971053911371320586707028272629182688663412378252291900296749276102161437839922610856383843296480289290898633935825743662449248712179421282276116474445795314029408217053191588787934548516955267608649539302904415472554639001992073581651471255333719497003768701307531570196503170024748529703520251520405478292110639548700320096993995134870773468379333393332195409694600739985145822872574337219393552816674091531053247691403474888682783991100889128688476241048690616460449937326257605062048470629984606882216326789486506804493669499302868236678117222559948647040224978507910705743320945363813246814621216576846633959735904087461576938385907799234301403369522956566941155388231324338130719614657775561495702872353552849005438058190492638287317403158360125643839971948140788823682362622493582798749788356873255862797479063338637587397288170469281970756987983486238396685338883679516129066781594605336559967872244987466645965853195601705837744587502150513034603219994635166495970330488756596384787789974933992716933366642930896047825005259088788281765385790856125103635884343674723283539447814868112950977324616741731354363445987330309839367261270067103862488860070498523035362929150968182156647693423388077911508494306675396565318960723596791591199231509623904904156061465933937175313167019534067533027100353960520544593078467722065742012471234697166995129755248138786300215486305096716753745149018579417924086449430111382534210941005776649070863805551043482701783760932485181895250834871331419355055618889463822025645655614775730595973837845218508935517381820423602748907822385164459363714036302130153342427857842110589025956129676175062359648295487322791375278772428741954524132224127560089481994684708353432145482549723294079113962485384970449540108079252082764154925766996365091512103968706366)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20771693301656339129550545007949314,168165922333020800203545399366346094098,6277667509716434834503149087920066263207525869420880868900,2466248593722326672720104011301,10385851542738455350479259406710312,1355837161834989979078325829808446653085225,3109858921414632362676747089450,28272990846016885912344382607338067194744698604636144514094659763388560941,20771653705709264727760941622769200,18580935525779334989997342729713201,25962128096456822802563099506816563,549939509884731430982042440486895825729077,163511271291118902777154615176695395901,11419353709704913482343217798172637033112286786,165507466272098520963887338980832982595,10170185269626682753226714136303664160451081800,11419370059878419667021023551340962974396593737,3723878399419406489255348450890,20771653708127116943552111371892307,18662085013551253298652487737423444,696982703330798934585419044165379387536983,117292999974351109872749768168692320255119390062182,528243725727600742959262597187926667564936355695779889293776795262,914749457533696081619175343019698848380544,766338391965153432166627350945972544782753093469353783,1257898205234768078944905639757,421287135146778903873534350609966773455391033196790481395660240734,3931900672130293233937608685408,24989077542822864854470062235629409,1388520224663652737631866903382317759477615,6277865080623292663578779569412094328512627776274451150778,33748788775719486798509923229937861137991730533820818670237629,93547479198366548003751734295469829833132365264830,3451292827882405668208599350743117892334737590278504119629239068637168,20771713137704694112373124061476849,87498573978478345167812664376695071197149055948607086551176743810586396730320241521081958721493940223]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2311388967042337638858096848308210019718871884557541463571711530554124835241009965166679958908727033193487346348881334776475772409488058625787614709591985177792077255409516470416044744118650011871961429780046665686016748345677269880338299742112757298125989186209987444416126272176553757226312105791192956255307262445096985288868673226211050177751140127512685641433931713356707293774718944120972620033429557284218986730134172962853359245081825686021920316092856332255321509785854722487705585647806461579475642265898041083386524992409858685321955089619333296258964548308478608535505601743434490718907869851662371632536604885863664178008902477088393179961401989727931583097802286009692432749361905933472664787742047601100107303588333266493311354372206212926715193768069940501616711704493762268060840378564428883210428092022784987523811145540470907604477802179764390131464481350050715072250115701958570318903697724085118899808695094475001578130177376732292167317321591840907234035442877043975711380817763538719582424182649532561488043166354306994367327330690449920857174281810651632408923453638270930030167029402850969430756040029982229210401190855058787655100446179396729199667051502318375195077212761867278282689365482645513348227764870555835199339829730335756129894238172900120084698288342617533234205626201418239490280087456676295877030618283986186359387158736193603840298552942605743889990076734825604340237633374458398886724299871749568688910327902675183923494299771626303432279649132757285438315268310772434691368236931572317329136156784335385917544823730302547899852854258275695143968970784372838701675070607716636822453040385005036449466841683072290091968340930761921495021499999507353674826900031960934924659398581070397463819939920660014038351757208366596273968746732887170530636825507702436312693832167351717577043949758862856023993620641379212056567475513281235236788718186421707147585081618639437571281333200898843899979745340036010707877849899217064918018161206140339363878971025432512160903824118876414308935779059866071034875946049875220502953899757881744531818461447828623857018989892809649473454649537697632444323302280935511106092797472868527064675065743259455841482360476546243872239732515552174136531092145238927765092869323214412954189982726480901258421331040966712114993147319823829381337751330653725436783596129950848518468379725071647399610696308269440406549895563939911883111166168068627645392217443046061555167551916820107864720498518702724365802500072238826847909932747510596768979470696384612796852064923184307075626677597823072662171635043478328545210203507040792476309164253965211169047752062243122236117110040692914519391672823617256561566043175583050058712404376594779866977620587420015301996773719584597814829261703550609608914796376361282652197900832097773162229330962618012916685732383422089520609742387937105567848154364920115425155266823321509922567623813287615277047988819160759029055680190547989122210501397332632)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93547166987933768575027752796299564575593925458186,20771713132875780262712809941645580,20771653708127116907457343655262478,1355834502892062097043369742067661232421137,3763492480380958378719895533842,20203548139802003062268759551260947,51428270755453712924686586373701438864858470685553375986333975,1393964742452574684671650934023486736349571,1393964742452812400599530241237551617948066,766340218842200095795761992393760086517044339021199788,165507466044309090516716259851260672429,766340220447870085638151224053683313619855783792753145,50825521662732833357554863691008918687668797533147716071078399]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 621400132896650349213718366537269996372407844726636164500171806776034946522317024108571933544548778607089542098122184748954503690856404761546802413644042283085480434066476136866883359565937513214498764612210859568205274432693129086968194209913397623057927047893580749585981640189876891107641810312009498738865286704881928794137488771771104825167789795284042041626759509749988254939322416504438785710143216518797656560331830560687487826974983816045386278745863854340499232050921208181372387500021611892945619613059738347239702053992111447809768263402767168468479111129306374651146589037600537927682929047837893624863578792561368874560575434653619557947118283883404575718234885526993794904657572383275946828687020799904595598591158237810826317075399643819825159882795810591602021700737767333742961871977868791362271218362824874490331452257309483576944464182744699428526787192855218248958414528669716425454975468325466952321541113672099516286785976413416335014223828630333656525975377917308923001509713472566624262068762693568897731812448402754918651895412319620359758944979122537441640064313489506487703601583148046009936975440270053182861716296506515613573721644817513700271180168889687970750645850193919906498124099157538270677192573171323307406830100178250368665167039991534972225695096037329094547139877969621016533248998594516646348076068385365453131244653328608441505147864294358794292747848256060122423634053432235016133241891034446362174406480380079948177872126863260677320539737516708986200021397772412697722038269106526364200739122803434313801411065212633128161941359239648618902645453105895799781959591195662454445613721540554396108979343330192792492780133797857234641588067177264790712976737208312424476987271874913866032465016117504961019954870784853088159266529821243114205148247843869963765771229489895984916403098949145512364288320497711342731358541951763422085127980785677077651535305709820070243992905451000854070449315699229247744528339087148533244171534341809758918773501380622015641653295699457662023484999193812455641162732689086258617903795608568170759924638800515537333595516972240586069589662722301519893522629739306018727503769550709740404136681112572728022073880381001890480954777230894131793406629032137940590588877369032073280229954032644290972615629642633816656432447947812959614692285298706592872999146742787232724947217386152162820206447161453492521492464370245838773074464355378722938188352798136973502814822300542051951832455731524618902943877424727422124953211885263322625638953090415135511733923558561002445924212567720347811671962764328125478498530177503646147638721276749420426267775907652341236130821655077266925700545970776230543531382267133224394242198394368483505672407055305260415641235261122182754032894937334835388881233701548936501018052596316576218666155566912739791657164)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11419010679158299962188073949813691398338394912,20041358196077470417474969109019426,162184964378319170262893458006757096299,93544535483664793777131582241542688241514639014766,766327430702873450394740823379856823687913929897687919,93544535483664793290244797314409829612410214038384,51427853725081635876186087554955784430157488830100039582104433,1897360154270696267397534901389236004657521762950695833322783279193901900502416244,766329622955329446749118128873248448891651723407670133,51427755732176929605777747763078150691453039339975636866579319,51427240792716169061568194000078586347122665953012720403233656,11419010679158299962188073064261871875694476153,766329624471916237185113456270376459805015931150941050,2228535091959916952034807561084,766329259007336590772485822875517891605981020892183421,267204633447923762114870142,33798380764743577287551,2535602256783293007496530377600,222465522676181211709356929,19148862829525142653518742075751298,251482546324095706861845379,372367600248345565317446532,372361697308262978403548037,18580826614861024081637441694612358,16227809574250409986346762213014407,170159439808130009951880285766380960648,51428123447291079885998442083376425562779548299877088144669577,10142324032617505684209158628883338,10142413177600141777082515439893387,10142403264407387631141205342043020,30911660040112826115123107255892877,16771075148725017987283223961081766389643099023,7493741923562440254588405690174241542358973328,7700023914144907806378969149594484547199007029354156014484,37045295853128239037333,36454063294047040322454,37045007622752087325591,36750364120730999995288,233350872963457267803634587,233350873107572455879490460,288967363497640644595432349,288967953919644155602287518,272041222278184211418725280,288959099356295622716308385,288967953793451003301084066,20284846157406093961190091038931876,20771663611646397740450655239420837,20771663611648758923692090062027686,6277772283674250025453228862490905468813644465132050594729,2268180606174235228270086077354,10142353746805225920159437116423084,204718312498083688731710354247660649390,93544535483664793290244699379022120710329047727024,93544535483664793290244776750864979956540130999217,766316834682181986633684914032639898446410537402940339,766316834682181986633684894230435858746626378845698996,93544535483664793290244694542433254405688219253685,4745371900553659382765268189671501506538546330795027155650708473691062,76737569280876502091963193058621961965307215251876549768788919,421287135146778903873534356054484888054690667516451346428638542776,3451184211122412780531993400196853127654952415289287928376824421432249,9367379062606994884272850715153902939498993442423619992506,63078595904675084749856515273478047129679017444557945892879291,7700023914144907806378969149614292797638890482715914255292,628634167548940305137362477536231112459382983749483689785163004861,28272101057514805498118090299788035598993700866513168990972652165008243646,63078595904675084749856515270719639423582390266912116177124288,6277667509716434834503147546090498879611541497773481114561,4745371900553659382765268189671510811134477201453473793214300266970050,496993802963243821764964942919674746048240036716792740333440515015,28272869494987475693606696973661573739950712965348124497901683611402517455,20771673518789209837744637963680723,20771623972177255674516876769377236,14050863421204226818425133919972995872260504539,93547345589902653032514722259457127764320069106653,20771663601969235529166646819437535,20771663598342458070322759295319008,411052636774753270959324131,170161468148154593514837871467682872294,28272923434629476104257080479705806290113095942108770621220098282519542759,19797810808792586188746440022703081,132938459421174602428197763438991391723,20771386245370815544668999317208044,496993802963243821764964942887773030701058436211238389776025959406,2292253689116879602467771789091114345872367,3451282949229920283804751250315771562178575374065907919792914977537019,6277772279288496271729402392983924970293953145330241649660,1393962083753639901543070434791917073218559]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 914026115505336943179875065683658935121437367493975171675511900167505747456341861426056412796873169998682478209183869245486097940292083291423866544443144182217114946937888458657242530799256578071509121528469536720226150213778741309534972680084641383157855235465799907891238371632628586886956174025117147903839812438493749988340324691533632601554811564721046513659546560926448753037257006448237125984139564084324127303402910634240494984242383661087761943371446791544500005887326515075436090303191989447743647464129881251039199329469506330682093224996477020577221805169889307079571427368848835304887053728361241024299803669105287208884907124209560668589599340774875740540873155117433967546279823314488787589816482461084847982134535389934727063172830465144742134111878489338680660887060501039513680369278747712911947326490554624158686702770776371913070190694084534418343111048126728746743991529030670057736245189276903106840757095149121222450747170761104605612251472476628653817487374865502033113533686885452391223587117859733039856818387356952039275105908490803701265604471177739475074288271167508726960842249208499653846499947900841439534126325310658173350751087972828425138704927501543085319495147743983796852270744225553611690249942975976095377103517165184263504128578961580352199410069638901311415946420017771047309497717381350230832430109119338491154504154393210430213276407781594483228890655654122127686594074412954126938039295828046503823939314135450484349301409017345628738859969018098294942812467476056933738019228318879864028131394549272800777765586894435853577972551801108678568061554997784688186161868975204548683363629090021169551020603446586471431054536979838786178967709373955494142657289239397026052139704347606965120707099734695513671798564333215114478197093273225427302183841669212827266577385115814912484471907147617558130169701078726171349921373034474057592534754368215219592296943462669729049596619103573415309817375982782555886999078790457557297236003872988797498616706213013932549160638246095515079758407955150645320904375653195765636388613794807755906967238255882383540221248665265583162597487631648046643061412550459190022137514305773750940665494468564364718573398187269982959658619686157095756107875782569584773441383333198396551765435434557670580990808417670308804756028709311704002385893424407500131194741547567064154885115894641519763055635571211444517874285395814013706534037299181595145415293699414395555015851399472756925550148579035498073056521004969041262880014255408414660270151302773396745708544721071052789392027280661797248802427863523151765341489385909360693882800169422865395204078198045234669975528941520056925953618089321157157087821807351537388920756769764102591854862372202112336306871426310013415488939135836358236347823263056462666087166040355444459277328441670579100110739805120460121904854778315665895119368139125334327703941389886437217253137676378033479879747442490214742604369995380422505587356779317708749670988856882463336813678043417696668639867795157225486927886776285068703136431617609035936583988729847592862945172642979936769471608288174836861474838435541511118650100202475803948124658552737021532872717595100068236211771256721279395863105899709)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1339503611062609491522427982137353684925461,6277808203731053757933210381269928971215785731441881791534,421298585536651405907272115732239081454491889455673483954949995577,421287135146778903873534339709628212901860903846648295560636939322,51427633057697468861319385106988369751805295653640005313903693,11419027014705997698393054296260678239695158377,3050387024349236269293706067098,11419010679158299962188082066381083830541106429,18662085013551253298652458745773310,914762088851024565538786896619468082691343,6277667509716434834503151359678745664867262398088124579325,6277667509716434834503151278539203729946297660099926441471]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1259435028867540707014388943934781671477971049636666622853508838259813204337052663467579695769528679224860348185753302400883437554046863644053914556796523735428724834152221909694383941244432841547610572309519989717487213748769542821069052660940732197246081923076270528979810016915491817970863813687650335276932940016385899227354624999798204907604897199254040596879270189897514082126893067917780175600238829166836383989486506959548843666689543437397309245998941753727403949966400782349833343933074033117879727892171179801022307071091247703364815391088729642905362703198461379582987687069334949590988768777644450363621367943965158665533301626608009891016133670278613702643903950354668881061203769523173375949927366023433523810693170393061160016014437588060475094693857801960472968043093257567758421771186447263172390008236004199341181603390944099156961902400429779498500802003316654934385041804739171519055081825201085646656013882234587791280779740994200792424531037781525619442959019309899986760664986035756530162595960622333948345295092591370497277359414344980964837626843157656104327853110205950357324910194421484469350558514705185703554270467031253692386674120791139200213969453231695615506542238736180497670515273192248289729673028088132226018820971478280502304144653070474681821429398928326099052461569377670016339527165835100611715467345262755990002639755315215422928423671615654827045050913269375367843119282907576165174594973159465182225927389225807047602334956777187852926205675210569163993074012432658199856530659630313269514585317456620002003440350335380900066042589074768446673883028988779673909131902086980999336650401491608803902024165503605541382219361430389608507816863968767269297584717445958849679544278028409896235998678247334415029932329843547820668328742450124503044078785601866294959704911893800789478702191693153393550279404341579399102832977187520613838254750188842593015394477423708841168406866179682439611118668819565714782605664147751146326221999110500445149282196813531030463633845899890831554444263858699492479582993565274699936467491314793170180592548900177309856863846239366958511098369255069279095654416812314469395594365296320344482693760333692018125094926244407668142848589787573198951445154124655942705257601954262847313492092211999799545659225316839928905032663802044522498693330981760102890474109248703613012510543199776361522788926995012878740774817865269939603238820806565541702882416395684818031179873125269267175697220959906959507452161941798661757586705188603738452377220166953542595963890673927719483274260093159707973175244494829429525821815979766895192340342440675285296864340494394879461977685001860872807701035900303648827317348555091460440432486048762533514771775371578270626963573594095727693510303658378314917087336397705785802930509966940725205198093398149409532738348953182183100316008902256)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1393922202045690913353036262727279281717043]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 308 s23 15872 (Replay.Compact.unpack 308 15872 426203161111140963540908359271824591783847166483885756164605795619364294128470900364167033916288578275667154326844785403335494867597032952192883007124634359258936280050162570695150290541168076859786837099078711100966519532305085755027456175955654372832031784740266399769226393466905629310719942052946414057686592531037996290947605170960576724652044481956367706208587596909957975404253648684755893928700888306745280656118985501479518311002466303039672197145435317330739556174361716837289671012318391859436152752540319135365747918117519173535187495894415684976990077171954116241378590084657106449421965601298810773309266509457335646137831631590817047272812302535144806585998521501847263146990453813723060453747802181768441769436460722325868275315858942536576682322673140906148417356674826294515598592574862921583628077711171563636180521775605223245027062513815683954128897858731416184762110859865647329200817864055300013828238597374728206983970331053833579365996455393037279290927142296222810979532916258183851352927876664961822999527591339290489823903825807165615005911555191362967683103505524817055488831948853959033135247337518116729580287937212671687131225017523971551604027460054377033094082556768113129339244463804902221965270550833880738418646212838757519231951390907774401685658870170311135879107010038287262074761762513629349544973132894208860107727110619807307225994009921565625360379236058252690530635902553956450819767976743285944924185621135881944901840717825927255575499268618636262557880819783857602709525672067352253283101881339075712475552451444029704657314925359259993594319489394244632185674643161735292643499614872125190559873269299188)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195424465962778880693807928769254415122382149501568879517761536 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 16179
  rw [show get s24 16179 = 115792089237316195424465962778880693807928769254415122382149501568879517761536 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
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
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195424465962778880693807928769254415122382149501568879517761536 : Nat).testBit i → i=40 ∨ i=45 ∨ i=53 ∨ i=59 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195424465962778880693807928769254415122382149501568879517761536 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195424465962778880693807928769254415122382149501568879517761536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195424465962778880693807928769254415122382149501568879517761536 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=59 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
