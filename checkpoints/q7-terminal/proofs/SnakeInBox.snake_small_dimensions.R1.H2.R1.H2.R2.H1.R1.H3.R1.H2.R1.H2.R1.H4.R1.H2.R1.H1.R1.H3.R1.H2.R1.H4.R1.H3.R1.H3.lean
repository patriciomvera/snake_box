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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (.fork (leaf 84122371432581) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (leaf 7379454317793767399558) (.fork (leaf 41232558546947) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 42334217707533)) (.fork (leaf 81000833945388945089052676) (leaf 112710479126669))) (.fork (.fork (leaf 112710479093893) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 116008477155459) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416425328771) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 29138736029715) (leaf 46732801122323)) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 117108257235077) (leaf 99516339626117)))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 7822230218758660702340))) (.fork (.fork (leaf 47830836387863) (leaf 47830836371475)) (.fork (leaf 87421443301523) (leaf 100615582834835))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (.fork (leaf 119307817394327) (leaf 119307280507017)) (.fork (leaf 101715631349897) (leaf 119309428072601))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 87421711769747) (leaf 120407194837147)))) (.fork (.fork (.fork (leaf 120407060603027) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 103914386186389))) (.fork (.fork (leaf 103914386186381) (leaf 121508719730843)) (.fork (leaf 103914654638229) (leaf 103914654638221))))) (.fork (.fork (.fork (leaf 121508719763613) (.fork (leaf 103914386137229) (leaf 121508719730837))) (.fork (.fork (leaf 8117288054694580748428) (leaf 1302559)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 122606218076303)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022437905))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53328528793617))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (leaf 88521357631633))) (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 88521357598865) (leaf 106113677910169))))) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677893777) (leaf 123705863938193)))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 23642117529603) (leaf 91820295217283))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124805778268291))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251)))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 55528894275589) (.fork (leaf 125906229436579) (leaf 125906229436549))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412526040113757855876) (leaf 1368103)))) (.fork (.fork (.fork (leaf 25841275035683) (leaf 56628003282983)) (.fork (leaf 88859811120685952352403462) (leaf 100617059360931))) (.fork (.fork (leaf 127005338427555) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 25841543503907)) (.fork (leaf 58827026571307) (leaf 90068884532267569981440010)))) (.fork (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 1433647)) (.fork (leaf 131403519221927) (leaf 8781442908838841073806))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 26941189333009)))) (.fork (.fork (.fork (leaf 62125695688745) (leaf 62126769446959)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 132503030849681)))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 7084346957107568115856)) (.fork (leaf 8855234388183685070992) (leaf 1466419))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 133602945179827) (leaf 133602810945699))))) (.fork (.fork (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 103916265447589))) (.fork (.fork (leaf 9002839869819446395028) (leaf 1499191)) (.fork (leaf 101717107957911) (leaf 105015777091751))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107859607) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719513)))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 136902151184537) (leaf 9150449853405299277976))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570810909) (leaf 106115557073053)) (.fork (leaf 139101174472861) (leaf 139100905971869)))) (.fork (.fork (.fork (leaf 9298023808194401697964) (leaf 1564735)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216607263) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 1581121) (leaf 70922862583841))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 106115691421873))) (.fork (.fork (leaf 106115557171377) (leaf 106115557171361)) (.fork (leaf 9445602264933327044768) (leaf 1613893)))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 97926090784102505085681668) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (.fork (leaf 4899528711) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 114912455614661)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 130306155323595))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8265082710607389065360)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605361344659))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (.fork (leaf 48933972254741) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352)))) (.fork (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 52232909938719) (leaf 69825364451359)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929469984315408416))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397716005191888) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 1876069) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 61029808136231)) (.fork (leaf 131407277777095) (leaf 128108608413863))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 57731273498665)) (.fork (leaf 66528037642343) (leaf 62129454243881)))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 130307900137643))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (leaf 68726792478821)))) (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429645) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 139104127590605) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 69826572574827))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (leaf 140203907735787)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 131407411994799))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 8855513644349823500462) (leaf 1974385))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 132507192074449) (leaf 132507192074417)))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 132507057856689)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943288)))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 136904835801273) (leaf 9445854497302812360920))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 2072701))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889492573) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 139105067180221)))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3178765) (leaf 3195149))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244301) (.fork (leaf 3440913) (leaf 3457297))) (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3277077) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3490073) (leaf 3359007)) (.fork (leaf 3522847) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))))) (.fork (.fork (.fork (.fork (leaf 3162411) (leaf 3244331)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3522881) (leaf 3547567))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3211601) (leaf 3244369))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))))) (.fork (.fork (.fork (leaf 3359063) (.fork (leaf 3424599) (leaf 3178841))) (.fork (.fork (leaf 3211609) (leaf 3178845)) (.fork (leaf 3211615) (leaf 3408225)))) (.fork (.fork (.fork (leaf 3440993) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3375473) (leaf 3408241))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 9664782352))) (.fork (.fork (leaf 10201653272) (leaf 11678048302)) (.fork (leaf 12482723847) (leaf 12483354682))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12886007872) (.fork (leaf 17046757502) (leaf 10201686040))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 12886040640) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 15301959780) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 102264245534736))) (.fork (.fork (leaf 105562780467216) (leaf 116557896908816)) (.fork (leaf 86871619387416) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 102264782405656) (.fork (leaf 105563317338136) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 139648178307096)) (.fork (leaf 95668115193886) (leaf 102265185058846)))) (.fork (.fork (.fork (leaf 105563719991326) (leaf 116558836432926)) (.fork (leaf 139648580960286) (leaf 102266258800686))) (.fork (.fork (leaf 105564793733166) (leaf 116559910174766)) (.fork (leaf 139649654702126) (leaf 105565599039546))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026)))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))))) (.fork (.fork (.fork (.fork (leaf 139650862661696) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 138552693194836))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 139653278580836))) (.fork (.fork (leaf 136355548954736) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 27] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)),⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 24, 10] (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),(m.upC 31 0 [30, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.upC 31 1 [29, 27, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 42, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 61 0 [63, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 5 2 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 0 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 42 0 (by decide)),⟨(m.bitC 42 2 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,151735020720139,46182978195468,151736094461965,81369497767950,310099059052559,327691245096976,362875617185809,433244361363474,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,50583172648986,59379265671195,332092513292316,464033908625437,340889143185438,393665701318687,94568470122528,367281180872737,376077273894946,376077810765859,499223113076772,19596021797,57720213543,62015180840,62015639593,57718050858,62013018155,230917039886381,160547220000814,230919187501103,230921334984752,230917037920305,459649822396466,477242008440883,512426380529716,512428528144438,459649820430391,512430675628088,477242006474809,512426378563642,398961164933269543421546556,58794086461,55033827390,63089512511,63086891072,34536232497912903700546,178141553659971,204529834561604,169343313154117,239718501879878,459650896138311,521224621297736,459650894303305,486039175204938,521223547293771,521227842523212,521223545458765,21745864783,25503961169,29798928467,32174977212080062009428,208931102888021,477245766996054,490440443531351,477245765029976,490439906529369,472846644777050,543218612277339,490439904563292,543216462696541,208932176760926,204533591281759,490441517404256,486042933760097,486042931925090,490440980271203,490440978436196,481642737930341,244119770468454,244119231500391,525629111111784,512434432610409,543222907768938,525628572143723,244120844341356,239722258862189,244120305373294,525630184984687,521231599505520,552019000922225,525629646016626,516831405510771,31947657332,33021399157,31410196598,31409672311,31408623736,33021464697,31947067514,31946543227,31945494652,33020809341,33020285054,33019236479,26577834112,26576785537,22281818242,66311590019,67385331844,65774129285,65773604998,65772556423,67385397384,66311000201,66310475914,66309427339,67384742028,67384217741,67383169166,60941766799,60940718224,56645750929,302267762492004626020765842,274910391472275,266113224183956,266113223659669,266113222611094,274909317206167,274909316681880,274909315633305,257312835670170,257312834621595,257308539654300,556419732115613,547622564827294,547622564303007,547622563254432,556418657849505,556418657325218,538822176313507,538822175264932,538817880297637,279308438048934,266113761120423,266113760596136,279307900129449,560817778692266,547623101763755,547623101239468,547623100190893,560817241297070,560817240772783,560817239724208,543220758712497,543216463745202,279309511921843,274910928015540,274910927491253,560818852565174,556420268658871,556420268134584,560818315169977,560818314645690,30507002302834934255472677865918653,3723878398533908715133967536319,295012731564574974149791937,27451673835331179581636,394127675786517427570020551,3367337155829698736959615799496,251482546378130106297258186,311907879299243541086212300,23909610725211147210957,2416152783,10469216464,36780085458,38390698196,40538181846,44833149144,3490025690,11543089372,37853958366,38390829280,41612054754,45907022052,116561923903717,116561923379430,402469848453351,398071264547048,398071264022761,402469311058154,402469310533867,391704363136410020340699372,33650680691584670011629,31289353326164871090414,33650536567599693697263,33650680682787769553136,394124871286943072905269489,33945864629959086248178,191337842970867,200133935993076,186939257491701,472847183614198,481643276636407,468448598135032,481643813507321,481642737668346,226526510551291,235322603573500,222127925072125,508035851194622,516831944216831,503637265715456,516832481087745,508035312226562,25962752060549764190503219527389444,25962752079892577304348280902127878,101210296584,696978714916347683765328088780951430402317,3050428136091370625695794991374,37635807919851809476880,257527913381994995692802322,3179184782133857213496648732949,111947714838,86177911064,110876397849,139587144321126226558567657786004550357399794487579,3733767402735228284338795843871,114094936352,4209126706414113260082641113377,461828554846805744978694435,473913975381508598435877156,2476177510334555939557612818725,494455678061052546466844967,2535607095586705494856107430184,3723878398829110705291095970090,2060145022143449308805405741362,117296390357397353511685126152612004619517305622835,2476152119350389026202514690356,113021456693,2416724952245188803111183749430,116243075383,301056917940763964056211769,291385511383846930658562365,20771653705709708026163038458679616,461828554846805749273661762,295010370147117758516138308,85080409585223917500413821525277937989,278084965896596592349352263,3268312835528038054057002471753,291386101679666085457367371,2941442254491758925938220601678,102823137616,102286266706,113023684947,2436495720376259463441191375188,297423793991242605182685525,309521760167592166357209430,28042366043830084112728,229723062631056051436032345,102284431707,3773395991840173693419877044572,696981374102783336584288512231770890441053,110337495390,2535609505025548435034754519391,478750269027835068952154464,484784271504135513069195620,102285480295,3819501137640591721,228514431490879855886405995,101211738477,2535609512110016986025940717938,308304126367774272855937395,162185370026511246986551563982979010932,2535609513438380717716632736117,37783417958417406103927,3783299521305122794240196153720,2535592580064073812629827588479,2535592580064073830226040197504,470287788290532664729211266,105505984899,20771653705709708188292620749050246,8600633083084023788327799076557192,2535609513438380711120369062281,470277161668759962972721546,67797605706495997883648211980384342414,309522645683378482124132751,309522645683378482929439120,301055294375075096216506771,309522645683343298557350292,2535609513438380735319826698645,2139382857244862184151906390422,102283776407,37783417852834490388891,2416744297419774144189433155996,309522645683402684265075101,105503625630,83086648552810605844948581005076337056,309521760131563359674536353,24015571433298488652639064568369570,233350725533615477018628516,3723877189608053071708579172774,309521760077484981921517992,309521760077451992008266153,170161387157184808187556202357419348398,309522645521242299274334640,461828407236833154376339891,3763492480381354750471275680182,10304702164991478401066422056653239,111948763576,28883300220580992939598538756723129,301056475002715806500065723,309522645611327497235796414,309522645665370692764242367,10304702166201142054406405964435907,20771653702081897369456455469699531,37783526058004213338573,102286004687,111950074320,4129922732009881355041239863761,102284038610,309522645737421677652578771,2535534550296548722723844035028,82956292565,3525797111177821447951515521494,5397352080218443683328783474561547331010957783,3723878399419406515654096589273,2535609513438380746302056534490,1881880445346907620353327534555,32616672055589132177887,3179184781248341435960600039905,309522645665377284733538786,297430878405763610013012453,3050428136091370625695795515878,2466237713242430244858865783271,2535592586705838537843216519656,2535609513438380695726400180713,2535609513438380695724521132522,2436495720376259463441191571947,2466273982050450724810612576748,308303240906033336071000557,114094805486,101209903599,2535609513438380711117683921392,309522645683349892941976049,3733781919733707583244231184883,309521760131528172617110005,696981374102783336584288512231770889916919,3763492480381408740881655828984,302266581756288516842918393,37488324078818037895678,309522645611314291016176127]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1322108577695062640523154190210886934689104449575428069603536680899297542839223703306307276789981501778311411460544171567772977034478190652741389310449426514751971877025748163670478701364858458446589208518364917330148215603624829064708550188999870307142814313659931786452965513522190070684956284884927632914142917126810285757726494829089216072695611350635820298120921719165124151147886957574167571095942034782918561516717847407145785594417459221321996565571290907404437778100098974202540305300383999585693396076372715384725160998043860241405948514140495937039542391883994485991355709375813880820381856798313002320918547070550127668876879352890394715338698378841447201508491993049380554023498997116401258109652698438325280900072215748995888601957684658103418636683407004432794380849643923795918897713770445065244230863250880472784235625664813046073315299498741403837634184522669391178365189323961813037859953667351124681963136955585190582507369441303770728078524885128569891587343078950915551729628260823051339886932175241449797238901624903449722742564729988990012480964391256583951378850835557932627015551450728107558465769011658785056751882793971943212439245313174817577448505804920386455823920774394956351722941335437163112305573129271518063938667586832876573192958721576508418819798107071658179246407749344988050431798235272819733687777895500348345632395585292760486854547340766909963274251079329479473031735905938719976345142439912382613490848800207719039736150510029111875865461858732825673834984537634997264794272827397980100692453343643325504605051771765056324319202095589586925810859274235711960901215175852989897650792276488026223642746710927505094690953507210971216159577116750067938574179624821698508582885825979003707060746091652181835274447694516000119064476985411229323963137066644606940403686366335175215654553371452827277232235098348127127178960181543402901885581786729304366446515983518530956149764544073787454413933686549105862992583982858672934658558611353229328606778974301178339558275595028068200201412719178196315501574827897485772853727803641482573491334558792255291984055999720618910844112653318557397926672793891098781387310033442374880019867062508942448710067383222365280636010694166197399862962130026714554043750266257402871291585359215928321995109769849042231959760758871401834074652766640010916943926057123539024389906529634147293760111811714519429673238252644381554480625893806047683335910286084835798728464365991682989267150256794371928760281309901483870270048798398658072490808156356945866467540780718504242650306652712831670792651395219024028664374787243780080750189010992551118036784653935520630496997651479215726757774090190340831384095405964741637703335439107099019859170140958948226902432465191092705260472743862301673544959095895121470853848062638795575294658642616413386583682639142676822361045916469503063033590687180271234062491653820968306459531278475707725311052792403397164387083279995388572157840792599542458732955548677112296483403701767903917938565256991688895209307888110351714545858125387567175672324363492804557995821749743468238054885297583992052528756418634454337991319621178818616554735476574672491820531062124508024278929174900538905343208979337293867321482859296518503516493322186365105391732975546721980193296062301927605236597599561690085609471579634388569720810355231860016246242869231778323175054230147612911070336687495620156039290281337387912802690229290603720159053766582974958580855121960702267938747792159533377696388217603548004855622820269775925485616594243474789224402453988174009038200752304460721828486650183044758096398472746608180063568928848158366444814608626868616191520392136373124020984883343815000698873363271816831924591022917172610128239299190681026004973976756137243885312356292861422780332244658568554730224037846904734664715755365295695283404639704056933208448192142280486134164369008690171255744878938283360182648316329084621426432410845155524634522223810375240393664054882045342059206535532759388583170653442458802500037034153296034624864262734846930443270112281831644766333519575862789359139088779178229529684139495147711496227235515492179316932148157609624567007887911859124527184856143094221385306307057273118882101950572959750112850789218667424244165772785431592171723735452110770107942067661120974362933419197480038476269980231001553503234)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3733781915305984538622387294720,33650104160455031427586,2476152119350389026202514788868,30830530399284500837764638853992965,4159629665732441675994727584262,356638134624984820550341128,301058836456188620449813002,84416119848346442007584596206913098255,24989077542822864908519858592584208,70456386216624323759461067773664432660,309521760131547963826410005,372358007887384040822149655,43204940494870398008804077117526118937,2198811232685478125122112393754,461828554846790351815905820,30992789678531565930422283925426717,3783298311641415349487571767838,30992789678531565876414272769593887,2436528362258832773967503987237,479948568225676996370371111,3733781910583041524623105069609,101210690090,24989077512599129068293976579412523,479958604479581744309408301,70457359891139638563532955323616924209,3060266366442401038075685769778,631607277945756658586032111525664624611891,115168023092,3733781910583005487027845075509,116242682422,3773381483992360453135567295031,1938453072505124126963317885607733932200504,3733752895034952956850417570365,10304662541229516724192954207572547,3783299521304960605267365433927,114097164872,4209150892753042071183292895817,29856974740725743986936139279012427,2436488466673677722497690833491,1257898213499594034883698889305,3723878398533908723922275439195,3723878398533908688737902826078,309522055369566930322854495,3763492480676610742045980365408,303476687338749369458561633,2436495720376259463445486867042,115169989219,3773381488715303467134850044517,85080409535686973115830726668577968742,696982703330828645146361929322973008728684,3763492480381408725488492253806,30506011840789780536712618435154551,111947453048,162184964378319173067663356096038965881,113021063802,3763492480381408776077034001020,301050571450086497807176317,36749337333016075899520,257527470516024240295744129,114094019202,309522350517430315079471747,110873252484,4209121870120538982411143484037,461828554846790343225610886,696967412583903376551116235834102146798216,24015571418791378817272311907095178,24015403004543193405155310282773131,3723878399419406482655862362764,372366714822651027402134158,25962752021863695313052503131984527,163514598081719703039442609691827180178,34831632655246777520788,3050424501049698372594478256790,696981373615926283982748220930853237166744,111949288089,696981374102783355927101626065837685215899,83086648750900355681845256572353122973,680645824944624516937202231289189549871785,84416120135595684984141948115236295342,3723878399124258614864468775601,32470161148251430589107,2228553225847625515833628431029,454574999821002989960434362,37192743583977506771645,3783299521304906568672933286590,10304662526724178028491843487175360,696981374102783361978372380764608531010242,2228553227175809090343743525571,116241961668,3763492480381354750475570647758,114096771794,2436495720376259463439580762844,307094608108371947339879133,85080409535713575534448343484636205790,85080409535713575534610490663407588063,256314707179050564647129824,3773371812585659403318149386977,4540129834176254691,32321614270791040504549,304676756469138290944414438,5709671416650001142840272022768066078205547239,25962752079892577412450068075025128,3773395996563116707419159270121,3763492480676610709047746138858,32026394321216353145580,470287197922664710911759086,459410703171527897864082160,680637185043761743939122031412482794525427,30506011840789780536690616122512119,33060384698677232177924,85080734133502650030519274997690798855,232141208409157646095979272,5709671416650001142840272022768066078206071561,25962752094399687247816819125555979,2466254643221887598878313485068,2515763782460643935792207303438,2515764992124405370963802002191,2377133843235266650885569975056,308312538371308845818254097,278084522940507657128973074,2218658173032152669816417489683,2387030109256474011974443537172,2466258271770738349567987487509,2515764992124405432543969350422,170161387157173928150219493876086674199,2218641246004390527169610978072,2278072040624558996555669771033,170161387157173929478132861205995131674,170161387127454900299108231414214890267,3763492480381408751883483222813,3644650234838908650420291539743,32174472690159508329248,33945143970446965805857,34535655966783267246882,34535655962384952005411,29517817271173190390564,31583672463447323906853,29517817271175069602598,29517817253581004346151,360275538129070279925764904,442483380261475680100225833,319167042135229309839872810,324003335781555780356018987,355439244482743809409618732,423138205676134613663028013,406215605402765844656952110,406213243949297436000260911,297422908529495076428682032,19554540751508868847479372302324540,1257898213499540007081870234429,1257898213499503969488221246270,3723878398533908715125376586559,3763492480381408787059264885568,3783298311641415378067088446273,30911660032861337989466484223644482,35049271596843900279592537636475715,493256788495342665231176516,493257378863210619048629061,4090296556919147956344774660935,113023030088,4169524719433412293938318611274,104431194955,105503953740,105504215885,475112864947218479671546703,475123491568991181428036433,282920816586834132208522067,282920816586834130061038420,282920816586834126302942037,282920816586834134356005718,282920816586834128450425687,282920816586834128987296600,34536232493510022730586,2317694585100622562435784315739,2317687329479453365614562579292,2317687329479345204455103271773,30255578934535570723678,34682797512225863111519,27451890034504525222754,27451601773342047933285,27451890003718199645032,309522645737428285192541034,32470161148247404024684,20284796639806441709963896967467888,454574852247070182097589106,307094608108371947340665715,278084522940507665987343221,302264220284781501363098486,3819512132756706168,2416735833167861145145346495353,2416739461273719756116578145146,37487134910811498943355,26043881732822558899625518589285244,308312981777792936201655165,3773396000105323926129932505982,85080734133505068915752721102109676417,37192960029468036305795,286545674791597047582167941,167502525477800362327216208234809529224,155537688445777277236388497035341140874,696981374102832883205835612903788915725198,696982703330828670541330989334585740628879,302267467019816075650634641,2416735833167915194939288753042,2416739461273719753907621893013,229723062631075843718976408,1881891329073773311748234580889,2416735833905766943472515978138,80271872923,308313128739176798293398429,2436525944407211570107343934366,411048357058066173695497120,270827721143586542874301347,696981374102783355927101626065837685740452,297428516934256593191146406,2535573240645593299669373326248,3763492480381300689674970960809,277154422952952319775224271699651990444,625367261009063525255533205211560501327004936663739599424392991668,2535592580064181918812093322165,1372183346196358543968610880030665218495420,85080409565402373451361176314947867595,34388838702500582396876,279811905220486822755186768686405522408,231611567812745326822836966539389380054220295874041365794979156143519595041780,766340952224806179713983964950700045241395265326289911,8511575687816293650418298144970210870821196847545870081255529912020879062256808545596298157659135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7554992135809811146430422555448670120713078546676340206244364064292342182524034176985154493727225996235295074431476690468697718008596877700865708486136508103300036680115626884057396533931610927332915730732841391953183771330554135066743987127046280788828184371379142166326338344642070578177289828430422912598190814544998126493135100368367485589083732416332910055162123881620748390108431650594953142020654212547502101459369185230528014464727590335921876561449917317997516904928873730623972774573071271597014787292202469921573455740048208729502613292032647868272224010142788829248910648048897216642671988960195427235426832131126355712647962290137869700592542141857072976804282628973386403650058098326274015213593688921578142892169895010402144641729723267535170867634681051510521413426572884835593422277617198880193681700877284905739958467393400363795161103075075081066284080265512707359483104102349312361776517803200790021065830233689971513567594712805574318838109333186457736763375359510852072289313944357370146891532699209324537150585077810257933787424073440567022041936440559616172228583982456688716206313802751450208888133133835841367758057707643282058440189572960402546589264140100323892275374524807338608451631735373217489611556764448691246146610633922680115945812159702475982195342181526209268288999313914201163502635352477445376188219313584631978757948854414565135946153582867313943963021457320494251339602379513927514038393999981724907583838585125278198722273503303076859556557233051063630636829738218920780166179252388375230876658421003417585748177703579424984916942858444414643354468060236130162360398786348720767251164474697203763582069325560695964410020232667669758464296857256229612558566349832401796709804551239436070675098898250659289509568229232329910044381320882129275659541531577649837308278643785951275718521834626334676737420723527449729805476427263544736458361165474703396565397117277028134046353536327218498944511735163067414014398759941489524401236007389443335112661795732714202181789992826592201997857336930910991248232686484946471321159700795490905485236444291112522786986660545900693405031344743646940891727231608336025373568342436442486357796744312111236290456321188907551908518249666897729835472459881146699140033671989594481579501771699749204506770819446743541737106787070864985693947834923604456463711404772871362939767470970605642411003062541974094201266653933928963953700616513190517765818251971620108275889987170142085086622202601591566972226615313471061947536309856415770605722110459483460368564877114593112294151091967482220190887343787654334039098037252562901268052524093069719028471415109066497306807963042860465111998395340317302526467673831422098049455788056659089058815025769047959432376543852756890548591651718453394644637757352988915651304335678768735280504681546764371075745361260375480688185459113869437859365826721207239981132974765553744863985131457085184087206196623662069402115920647097116295992716689851386988205241948765042137414980447352242530891029923785295844841244542578635713940961059012638611344338643508207733135311942045017016798782524829380746882572469946280956162033095593417602013683479863473939822770473749087935475271554863667075870049363652470226003603562043213813035203991833295796844016541237097063935546652798844773060229786215016259336092422827140288960340259670099856427087697999215706437279629018175939087814913032349622729705195849136447647021224218240840260930451083087332134528681269996271412016427379989940573254233038882657661956759346301247142734343295069275870087148323287772753999503266829367562561972084947155511017178572673005491100145711172718132425464718419259170204372366567188689256676014932715054502908170438258312320609845554372461098863603172682257659793181940867412797294534)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696978715322273223973710376501422668944421,233350873161523274177778727,102285612074,2535573241531253212169137591339,2218658173032206713011945935917,277153449228916991009379161167478527023,291384330143556117121471573,2416730997464582686614689027159,460609592719251970575701080,2387020434898185801986774013021,29856974723800044570495395517994078,24989077562165678022353925388538975,4159633292952730481638818845792,244588337076039802588686110220977738849,2535534550296548722721964987490,279289906678997778231399525,2218658173474874527585446728806,28272950397867152467532198879434017332451525703104357722594522805671597162,297423793973217209137468523,36306615475246240863341,82955768942,286549955535164229216441456,6277844127807388629739898615335236391685701953326439666807,2535573237251068082550569997432,2535534551181992440460926030969,305890702469599640033039482,309522645737421678457885819,95841588348,3060328028448395935792596391037,26043881727984345999176293940335748,317309547632615659758158690172641915485339541842367626,2832520458062155433599218324624,3763492480381246525530747344020,26043881727981984815934859117728929,170160494651867588470210661073063253163,308313129279648350223537324,11419293828651806548417128128439496366362530997,2287986436843855914930518725814,10304662541231287863867394925827261,309522645611320897482626239,380168002392596665094567311982422365111180523290694854,3733781917667456045622029194439,5068680622315439938235106248939357037134379435150433123075338419705037,658856453806637001160085835856969646347470,4107742508908418258,18662045389796671472433365094569171,86238945400686715514073671400502186877637522953431,295011108088942715088803032,276877220794723277468210393,2228552016921805903403476980956,2218658173031648205083621790941,291381968834106118040458463,2139420334093258523610740036833,309522645467177120492655842,696982703249649489134168797521465664574693,37045314008291889779943,156867727846910454503139608633998447848,304677644146914154834728169,295012731672674566862410986,32911838036754411623660,2416724951802412882353000191213,10385831803405641748329126239180015,3138931044100527113658425496867835318437169976910536709382,11419370051901996838603929705023149524895208733,295010370201160965587342622,85080409585200949090504828480282989863,3050356800613450062417428780328,309522645467177112707241257,20365995605281247586097345128961328,303472260534549017392715058,275662537807290264305571123,1350403942564537833399225782042702287705396,144902403829043057225597377790586197302,27452052210267646137656,24096770406033785638477357816878397,36455018197933184128319,696978714185903634628921937929201616295232,224885882604043194320360769,34831632655242214118723,25962752096817538851017280992875846,277154422952952319775224271699652515144,297428959638095568348845389,25962752021863400093072131648689486,24989077512599129068293971209983312,2535592586705766480249178592593,25714123101295973877070237177899863084182332897270429345060198,295010370201167567220512103,696978714185953157066639443543868482524520,309522645467170511610942825,25962752060549764262578405214033259,276876482834883922386097518,2535609511666376301565629470066,309522645683378491520423283,27156489905753658496374,4120019202840044132796371834231,3060342529211758617482721498488,272040040677724198036313465,291386101679666080086037883,2535609509748473419229479867772,2228556849082877147605302121854,37192905966481298560386,85080734113695610434880810926968804741,85080734133492979066594167933251491211,2416720116099134423836301366668,85080734133484510092530887390011889039,85080734113695610434880810926969329042,259947093583189105867265428,276876482852898333780481429,2535592586705766442870347634070,70000067488985028179767497076697468581661235998555122207350350956304447661932144875517924544095229361,25513206805896060534688887911347255536865342960923317798835640,24015403004543931401038843736167865,309518217906306064357266875,25513206805905926830570191918489769647017240572273437735851482,11419293828651806578145828566915572723839997406,461828554846816746537981408,1393965405119936693077053824904035022214627,30992789678531565876414268742538724,3783299521304960611864435201509,24339961226686310250395827815454182,2357324384901914691888170341863,1140438597842485970546906987461879082345604910275565049,123626479682905264308842688850356737531,766340951778698704317736296954267309126142560430790143]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18152188335694359719322095242918867205004886820474189831778971504056921680858278941163856820437187803712601015611020469543635741796951270051715739154543167769891860910971923649965706564522910014142933410388470167862319506511966232438236301624976942795390314307178268896940853935713948896017355099369315305963622472708538594416753025334518558161809110367312087841249022839932912566578611329451386920502923245756776799123576448467217162080596014101440921543783378979739430960719084083564998996501286255178923254286114886487881605883711093231613744688581193847813825146815087940237850500989003455274546118729857746443285455852304470257213421697479118181018436260774045701104363800482924838963788252333651277147524355604958401701764446272751067070544105232723595843576548631009585178793123780678257349897481449812030099775155009021044945230293884579344761573880283534343824342285861036444275945786949316358225974332718195364634552131012280390951916947613274081833683981831049171986703512201611684626178259602838651898785400829220194732671248093434580794698192993829027328232212932066994830879558131451683404554248764629601717101031433248974006772425437974707244889457832921498762084340419476670000908500649333440325004336705518651483637664636034385236927928055778404916832117278177256622213273273469293329766182089864596883838716367848975598518343462926010611447190775938755188380114813794003225112210592785902827294685936673350986969163941553923794845964145414828456901681914568598740462098699125915540711622774915855586767591403919617938874293013609641523495319657453942633549126788050748371685815193786170502260504838145112172504564381612973702362847449319412046090986830329073111610891917896665690915245115801260769049134033077725573939705845835723007553135245108845855487000546497059694362426748457319106034775728975160526759406439962159340856384498170346101144285478830324266718971622062465068503248345185342994721332986476494142147417386265654460494251186482715867400201559310441062835187831267762355742440249412539532539664407174075494851514631583470568505335334422353488887496819663557203418665061497662942026879655442972784550748143946197302446184360270267295652769507054068014289393533051311297111144712369850957344306326024286375489448150903268557184584543827605753788600615967886383319610199427286325092281943870894386703252363246467721233834697767703573152107791755562121857154097556412841287777454086531223807549806001543100024528069046298349447638983333188048040365696799313635344867831006157359099802109960906609726909298224142784191117712319771401545725894074165145358489172219293623846214524767764964529509896319583210058908879861729843843741787161420399671839935843351171187620194274239141650571004030843049224315871554932161648177590253022709088145113187470276359193398864571732113636257225327466892124999536085829326786941913797168064321735755474382312847148737736585998050247554384804310904223390905590175748010291480497009287515885175041634106570264820728872732878612646408230014421335937905988280434554724913921912247122925402375901821057912364571365867745678440951671525007618023461530750724947482862521284966714402723885088206263762364223228303983287595586099844089290069973095521662337730785742328252526081098477193701559256816258576764584784867451041478682504168726752133114309429075985720686104088485231115371112)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11419370051901022926416223110671337072547927562,24016026984352613386135953000928875,1274166737589622832856740115485768701253229,28272950381402263368944087555528295906812562968260925147782721604689368875,1238086335986491268133580740396,29856964820279730287453196325001006,301058541308287839143499568,691536856231969060364920366684918390986546,11329998275099413221886201342199200397278385973,170161387157184804055089144904447498045,102820190014,461828407020607583086942015,3763492480676610735434146158400,3050356800613450082206221506369,3050424501049698372593137063747,24988522910625383073479552463050564,2218658173032098626620889044805,4050661917871631396599383660359,3050424501049698372587767830344,18243686561005654557808087485114705637470836557,1065681701128784267321395332142932783121537472054204244,24989077562165678022353925388408661,170161873875573619103601380647902189402,3423140386208716636,309521759915285021760067422,3763488853161210035830299432800,85080571794990405781694210867874371429,2505877187107655354400796120935,2278081712621411723947773073256,2466267943767591076960090789738,309521759573011450078992235,455773889440793453876877164,10304662541230549831941871387678575,309521759789204022328334193,261155133526676654541412211,222466703393909317098968949,272039893716278750673966967,233349840089919731243095928,24340010752750362402902629859858299,2416716488878863553430177355645,5709671416650001251754816520731342320740636543,2535609513438380730910772795264,1393966071762393435437805553917629690615682,32617663014660034664323,3723877189608053051911195858821,309520579431856254428026759,3525804365175551058874964514698,2227012519653604516969650643044061765900171,309520579431796873013663629,2357317124706043034587751716750,28336937211149866538896,374183153098463745821511475211967241250153042697918356,549939509884731427354822205739844720662423,3763491271455481086042254514074,309522645683402684265076635,3050435381382074904257051629468,308309291618259886177228704,36749391391605303515041,305893801954896804196718499,2515764992124333313368958769060,1842250647316016467262979250086,44214974365898902536844484252674918008472383723432,2535609513438380704522493204393,5709649621959030277442704766348045897815594923,2416735833167915194939288623020,2535609513438380717724418381741,1747775317402065271117677949745274446714805,4120019202840080170391631828918,3050406367162404153156858976183,1355848464654430051047786185371511336802232,671437375683057604647930438034640251926948766224063353494144980926,24015403015424706445376282373134271,3050387024349290319090063022016,2535609512847994848568916416449,3050387024349290319090063153091,309521760131563356989200325,36306507388855183972295,297428369414349415783274441,309521760131563365848553418,2436557382677474330519436203979,2436557382677474330521583982540,1938474340153056681988588876679491552417742,25962128096456822802563099775244240,2535592584787124941598610724818,2535592584787088910602568505299,155537363828188415076355337539832059861,2466271568626570575564973414358,302264220284781517201020887,25962742176372263129407868882032601,20528145930086162822624006834558939,196734912025631659155565027779706820572,8600751901146032489903186796156894,31288416254140858669026,25680714304861597833188,35049241881443712377145271124760549,2228552016921805903403476588519,1393966071762413254568725784176414590572521,170161387176995477069626962895728023533,4327282088968797343881763334046319852308926642090981453107323251857397,295010370201167567222085622,74445774203715786664649797383481399288,24014927624686742370886763183380474,16414045439516299805913073099222574590314289151]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 785125182880632772724540632677103864757341495688376658804648767909608393580077203292171750249996207962582025403904563713994635484807237598173911710275802950518138720668125904482240582784338309607202389898240610316549354817008346191119425675661385828176810881667560136341222745977843691643800494230206389121907726115814014633940659303645831446235018107504813439287415933283606750382536476777926850601235744760785364938551213347066729467166510870113361603869625941202829606292420087522455123110368605285541722560905822156012806424729986951911092293636467373454731958956013097172964393293199511294076846785212658640786292627320954545682656682565966434365505688875006116411345841381238488293871951579519584805954880366045054553952191488324908293017396235096910747113608001230215876691426143836497931792245694098573859432726724364892238798841744542260085401480628994007110965565572056550572782103185077848022347220712994755818407463436452045263184867086061491753976806271598167863319473659653215018929149153550053260243105111003771791776471758624378237736166471685950430219357727841821921549790952036449110486007157001889358935525319744668123258574355512777786211505612714613662532092390205161693554972270834330710232866904559074896554470977492925896772132649341996009534921628453329261755920994728370213299637049599553169842085739098102571706974744387602407239763847312391561200347073467415478091414730835627568248499770383500078514047524877852037873092585972508002606491663620034647253001104036856447615595585002276873626051122847772421393332489205484986539944431084061708519457243759367616674792076470502365195724519578115714758814397962393805234306625878025219837428130056693874806913130351311889471043295237954909863267416200240776461051495587729226404943442129374622321707605052363613010126192733688791316676242117037199139976196406169575407390426817583457009649936351388551009901836133456011450465735038882655589394623401655007412713343096933672591373785704815981821532594531552667882810098387834094565618523224952989868834399598684947461054288322881992165414397702849427194554691851757893097623708292297438326667563897027449015374683852883321111394858373237362813043033814911084512497503880930581178595900934935679596863129526450514323131466726953887913006451830647558488901447909409975775575292182307106163732881240521649878887540917165898607209575604103116488219306154870318459952654982578210081756740934300516798181494667302134759456305678796723508502963350674778260319058840024539901576690962717345119529466404827634281105326304287779215349954169849029029463949304529286334779120596850440569804780406820568904065699513368823823393858313486657139005738247087930144456495129352059256013253198579371363460904261497359086711254179862602183803848916088796338309588051632810547338568418175189853098338654201881980740065599433376221572327137274243885719145872784555123949177530901977981354583767193644532106101091096791722897989558210551012952549929619502038213802138763732578934950093314503159613966646550624135232717152262798516278540453685982835839630161731667096486154440947603549050536193787510491481074682967693506663019516531905023003899186014816454993409240780876436113333614076273604117532413)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3723878398533872664338930374658,37783490022612004640773,2505882025615091113713096005641,745385576194940383405553730415203624406406491570771979,297422908529501671079778316,696978712887878944851374525505052100007949,2069166696128345225447508863867476994955278,33832128924828120125821589575047184,277153205770623905612335743204943075346,3060313513663706087304756205590,3723878398533818590357076351004,36602663981589582616614,924931777783629687219590047155542843048823326352021561,22717170333583424771511195684870203,37487243005998113790013,3882326258719940343936451811392,35422018535405181605954,3050406367162404153155515979843,3791480618622739912361560229512117610693302348,359059823871623119900383309,3060255481682175350000681490510,37488324131611509561430,232137076789023220387846233,281713661888837758700296285,37783417916627104864350,37783417958408547637343,2525689065948707451321907484769,37635411574486292732002,19960278086147424687370381167499366,276876482798848542256011367,151133585935835589569189992,459410555597586292834474089,272040630973543352835119210,2535609513881102575493447620715,309522645521233511772428396,302264662988605082016061549,454574999820965605759785070,411053227052551430178740337,305891440501511969968035954,1267801733813949090692437678195,1257893376615922043660958734456,1049896472307865294177635113081,155537931874327154052499199695538428026,3050387024349236258299932612732,10304702129925102784113584255572093,9817805478959668766838805465536638,10142403270453049909069244167624832,33832327020622881016240913838643330,10385792185693475230774514389129347,10385831803403870788840456084297860,1393966070788699087696702528348010739210373,10385831800987052239343518724790406,15091123008167146522075523541244039,24015492190628864643006710911539336,10385792185695836269885367168309386,25070296340730316931745904729921675,10142205168611741242949953351456908,84415876746671973370733302711711668365,84416120006802767036113277992681085070,236630168396478300087043061359214991503,67131287827721168169719828957738571920,213351479175056795790732156204454549649,3451264841448396890916877671773692834167892539866898981984591227951250,696981374102783355927101626057038639700115,3138931042638668686165800436755354380098185255366554753172,528232676876073894516816813238076153816590332690841940058263656597,691534197289090749127813928426111381805208,5709453598047630196519314090189965456724236441,2416744297419774144188359547034,1677068371670753600593998911891938563758241,2416735833167915199338140571810,372373504827760416759912612,2535602256193645803446979041445,696978714916070380360382073191302124804263,28042347963452552648873,2535609513881102575485661976746,84415146312492507355898273542662559917,1274166735317992956038679418250483600267442,84415795537755828520043403888373799093,1257898212318209692665838442681,2535592584787124932802786138298,30994017786377898254674456477505723,170161711725256064053231139056433043645,309521759915322405422930110,430393531643407235837728960,290170534257403017484081347,1267796893830737750308275656900,2505892903733876423708277283013,309521760131528175302449353,1328615239042711351141044206864313817569484,31288920899224704030926,1822466577016127052733388953807,308304569071606643158718673,2535609513438380704520614156498,2535573241530982873046192789715,3050356800170584100455439964372,309522645611292308568742101,2436525943521749829174854392022,2505885649293406934004113479895,309522645737445878182713561,165508034357877941549655576294008363226,263573280728146656814143708,631635859755516942799583328910709858900189,28337333719231024634082,290175847027696876595222758,37487243104964090763501,20203696714369596246749858442811632,19554580372846190014905901355571443,291385954105731089848113398,2139381647728746745968543930616,2416716485041508486718147172601,2535609513290770771524779251963,2535609513438380717723344640252,2535592584787088904016773519613,170161387157173929478655283160816621823,25962128096456822802563097896196352,225993748123297664182642430146966755585,304684285785520993186748674,3050356800613450073411470661892,3050424501049698372592063322374,279811905220486822755186775288039217423,696982703574088823093889658419789171923218,3842681952546502449131768650003,11106805690896742042550272159075578347995863319,2079960525695456534581293455641,309521760167611957567559963,309522645521213707139389724,4278471909355921905637561997601,302264220266753909519620386,165507790830266261090576268086577273126,224883374315408254658484519,37340732067864687483178,461828554846766162560096556,85080896392761338715544414417597962543,2693850619857224027070871640369,309521759915375181712628019,2060155902623273661480957253941,3050406367162404153156858845494,256319723558434733344594231,301050571432061099081242936,301049538324314381729175865,3723878398533872686337485445435,3644650234838854613822638233917,309522645737417289002293566,37340732028266162755903,1393966072005861580053508332491287100725577,29856974723799454220597860818655563,3466385661141185776982508378444,1812555803146926324958976579917,2466271568626570575566047320398,295010370147117773816502608,26043881727983903277318524911262034,75530649170070259803523571562201134961663438122699112545655127,3723878398533530359980925163864,2198811232685460106325556402521,1339503611224640976504080513083081382500702,2436499347153718307328715692383,4119970844478589502986792474976,20365847024664450312924813856676195,1012748121562419363268428543039043153303908,3892308352275585684643925596517,3852694271018453515847153621350,4040861164074389980213006899560,3922018920302993473822690974057,3852694278103012178428340017514,3892308359360144347225111992683,3931922433532717853440697571692,4561024039164517858134198911539033344412410679037368932717,556773302932040751847600891151002197351345659901581679,18243686607529851354858780431838919354449336688,1012750780342929491594304355894836433394033,33183864288462657484598990573082994,18243686607529851760905531464284864537988110708,4561080912769983706220264211445280006282731109865821968759,1012750781316604006905566364672278699121016,1012748121481339249711014661959029230803321,8296557851038435570395226319456631559716804986,37340209683285479627133,8296568741402431440926244781330535959532607871,24015492194255641885658020816918912,3525799527258447132141183703425,2208736510122649265711853345155,8296432611839339285225130485805929206328269189,2109703727635435256167126374791,8296536068313599910259693291662879780931574152,696978715322273227601225777172449145657737,25962752096824622490822376517245323,84415795567515961177601501204367513996,2139382853850607218198875576717,2228553225847157128277437028750,2466273990020326920764349258127,213351479115639299944514897552012351894,309522645683327902709422487,2535609513881012426525422098840,309522645737393088470423961,2535592584787124941610959247770,309522350427382523064326558,309522645611279106643564959,1012786674935244311597114647679235954383265,1012736156238391615325003055817730686065062,2535609513438434760912161184173,85080733895756500629881883407323929013,1393966071681323180664252019684822937835962,297428959638095574791592379,37635645818847963879873,1881890116605854540605524744644,257527913670236370182445510,696967412583883564673603673563082477541831,304684727642469888578886089,1034582026787847104762750624130248323439062,170161873984513550453480762545056586203,3644649027684030510063299107292,1012750780829875698856381595825367856126430,24015492136224988880823779756382688,10385831793732464303987615941827041,3525793483219698919139366246883,20203191569544932003910268737100271,1050915582103913217882679103538782537587194,69429624532549988206386517007714161301014242466299,696981372966463282975253967034955984935420,152379966804263319091676535573916614064812248406527]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 628010401186699067803587519365602688113690203834952593188983068922165928181361523340502748017026167462878711834468241046844321790100311026325322063559415673024620647610795993926866871708645588527062633815009311785682016655857022512731072811300807331076118990774957839547560479145585441403334616452329644096770370069465135663490193506370253579113359183330511712783009522035086605174099129744901943712362054578244240598223144612463755850389816033020557841477673273100496261319881242989881618592796862256906081425014225733464206469017423941850081187287411674553053441382918793916234681727402568049378536384306677246611690418320827417419406470767671543894912487116461285887571352394939031355970644625652261023038216813387996766884522222236853208065759601367944833002558408113655633905185643442996860016390351192626329205125555742688449589044734585559354825348714598279287337611927926739674346514066899265498643189567905319215694551331826627009969654898929819442496523986815553758486518432198839358549340635730242363314449926197180830760029767865308379613415406758923790696225096141137534091343531228679522262000875420003625438130767406178835943819247877043610937919665185226053228507373935705203573566915062546125981197708024394384519705287695431428358950286193699126509641501519964760238806711854207125599482062031574600528515623410598978721196719734776813628569085896406518464339621056381898244014618215451430715640781124004954503836699672281157726050222921719962170021674091663544079208262523037276910121542739751833220582548114935183900557975642707203794486810264293650843316305198059451393299307136518547587388649330647999010484615448914331770112893327022256816891249816442126297652412959088867994286390916133409687253399682807024688945014114296913599888005322452233617274872691687468952094797258588986458921626454432769548786627362297364825166945993536655368433283067586155295908851004445373647568991915950125653714837274139969168047202889497502940995733505513800569459152703669639943117749269213901238402687474822872574560327252307123417116510019573873664454311544878329945165459503184862057246470370407105352536183088672996787118919305184661854322287526196419525420954559050691344681617896257142170926586726924862359168978171361927123430234115769011883409121780385575041578358386693516645148403731866376249405309233163916637149511114988972666553362575792930148573264406473519843980373518103405081583840288506502997210912970429112153777782497928717821137115950779935661795719229317798817329908329517126562484133835618386063899473554257791820236823624192574582841050224444769700508742931737339261354831996309163721121492304173905628050067459011111969348904880584506102848896050843229632664505596943072567305328519957668339627195253504454017934236923983210789238312256640790658521098981896241167887465826292176192543230802593189226782633321083082607904954026479131779336120279843134776808644569938831945746027128938726149274078646835757809041953789147836353650216383155957368628887583060196580381256995309804149117459429001451579741506419242172031692701633489224629691526931144048092723797586428962892399276038048952948149530494029662940749073018237904411050646063198999472398343891184962284841010138692806296511048899659565960881873044114695715499904583304537105056231110700803205568636459099968377212480327914470065431985251890261297741964744407499008441685445237046312248308444562209142860519231726807619880280059333151188778739447693406743781561773480773747310148123747328760009060281773450089255970407550856916561458201198449760735686853922344294203330961276890684998265689414849300190123370317480716106699951719029640618741472112818411561684327863401452325932683813538980526365001811278719594967244350840348136782489979226753508626786066532723238159688565263326531632516126)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5709682307680071542865517786882694772717394434,297422908529473087269968387,1252388663510514533677377944755733851347461,291384330431837069465754118,307094610071945784262990343,1355808582865083977411736637407757934074381,309521760167611957566511632,275662536672268804435384849,1257898209219372878658545162778,31436548886215157979678,287133369458513521128449748148562958882,1393958760278249887178221021078019966638628,3783299521305122723869572930086,8296536070307198445673000055500412241913715247,1393966071437904593545115353086221549902389,3763492480381156550302202993219,37783526016212301486677,2535592584787088897419703753305,309522645521220304209156705,31436512846421143689826,309522645665370691153435238,309522645737428272843037287,28485069849815329577576,33208012896797813873257,276877220704646869425494635,372356974671531139325008492,305890997725591199973972589,372358007833314454061357678,305890112173789270858406511,20771653705709708188312412492733040,301054999191141112865397362,309513494891216874286914164,18661936446235444919073611968223861,1267801733813949064304158612086,2387033736919700929538910526071,3169280050826692272139925953144,128285593518544093979819226506198850169,3179184781248035068031240804986,10304672454427731124352693495110267,10304702149267915897954249730955900,10304583290099183026836451752188542,10385851610444499300870662751722111,26043881727983312981501561618963072,10142165521884764038231549381876353,1012748121562419346340958311255606592576130,421296977715868761097716429250863130444274149974230269131813591683,85080409446521439331226377345578441348,85080409535653122159773757137777597061,257528356446190115056687750,71786750255154611560057517348058438279,112909298058007477844389976728474690251191478327946,20771653702081897009168485277571725,2466261898843615314620559727247,1257893376614931234149139487377,1677063053379229699576203739835772177259154,1125494378359172639303260617885010022470270874892311191,3763488853160777663870545042072,10884026937243897532069148304969246812118620827,286550102550648480237820574,2476177510334555939558418127519,20771713132869433826140116972542628,307103759873319880445729446,232141208373124451031227047,29856974740725743986942751649831592,295011108070930515604150953,2198805188056506154966439500461,2003742099368712667264247113067866976230062,36749859820935689575090,80427868191265308566957683848541903541,170161873905285388972270069099171486391,1285060426521840917223159052494453521685181,295011107998866309462497984,210375524880676382836038337,1393962083347793630600385184431261945240260,2535534551182010454859167210181,1393962083347763920039442335304664366258887,309521760131525973862292173,299841053064570187243887311,232141207166150953460341456,299841940814130934613449426,232141208859506613449038548,270826834672990930912221909,81756933848534357692519516704634182363,29856964820279730287453195519695581,5709671412662073895343855719628955127978793718,1238062155109366094078000536317,20203617475326897377995964255378178,1393920207960159757050360221759071109552899,224882635868984435608427268,2535592580064181918811824888581,232141208859506613448645382,2535592584786602444881293974279,221259253295808386007866121,309522645683363088960822027,11329998275099088673640116007527498065869871888,152879475526185859703672255040519478036,299841940814130934613056277,11329998256489734473378093564578940376605072151,222469359995293901565762328,36602664120129123425050,2030458638093624928917679938331,10385831803403281015463050269530911,231604720538872036316630521294316175930565919894025729529831472838455644691233,29937906280926999404423717328132898,309522350535468910897961764,200059199197423565285722829818145577770,301058836564314606005328683,17039446328262478748656704012184616183400799021,2535607095586795555852462758705,618747078001227549702270751991284365453087282069013306916630371123,3723878398533872699523302988604,924952969557371001264181591400269182550518841550773058,1241473703035893676873784233091580942392133,305893801954967176964021063,84416119897888222538150001747999333194,232139436386788674066750283,276877220794718876200475469,297423793991242609478179662,2436495720228595432262971628367,37635879973044040309584,309522645683385077314591570,20122408561595321967294939749718869,85080734143383199721626390246577937239,710933499411931081933367081042439703701165251951776334518593723231,1350402616338675437877422097699664854391651,3723878398533656460770491013988,308310325320554328553397094,7871453871556360093039554951516620187033552946883341785964,556773669333425918512409023057398136904679741794229101,28336793078367457155951,76337109797101094521935895878775975998771339271775018234878842,10385792165138046678268707366706046,19960278077684648027537067030158207,3723877190198438969443599293313,309522645737386494085798786,2139393737577238715814478748547,2535592584787088871020418603908,279289906697023172663286662,295009337021345648611597191,3723878399419406447471489751944,253901431413351854534925194,2535573241236033225218302417804,2535607091896960308352077568909,2535607091896852204368834632590,259947536305046874896702351,10304702155317857622291826936683408,108162094163705192277410178579108787991824411696018,691536856232048340511687632346929394359187,631607277945756658586032111525663819471766,766335836433808616182557345210467535183934344572705691,20771693316163154681712055216020380,2535573241531253205581731503006,9220415133663525293664434601887009054265042110219769027491,1248213747842595676269900113213418146806829407338175396,696981373615926283982157780998709385894821,3451179274005771224448539589351861080900248556053343578837085330906032,10304702164988673973479291074091953,309521760077513567076326323,295012731564574960190135221,33832327020622881016240913838119862,2416735833167969238120587762616,14318407026049481629844376046253218470037199802,34156647478486546852604745595624379,2416744297419774144179230383036,2505877188731221034475227782078,1290435816098342059618148597386228392041407,25962682755250377431154673724070848,24989077562166415892116873770605505,85080409535713575534448354480558087106,304684728561435147316403139,290168320431994189867555780,33650104151658129169349,217631442927400348351372230,34535655966782994684871,34535655960183508999112,232139881090491989481659337,304677644146914154834729930,475135296908640830644952016,470299593630182313946127313,479971000187099347343776722,37192960029468032146387,67965491184029184978043237928001975749390451907540,67965491080571380840771593158081322918865437006805,2227012525333233807966159720683461835267030,37192905966481294400471,4050764683650226743725462723545,271852114908823883686699887091121953754,123626804359937012561714644125034027995,1012763409550590279589261025324295844699100,35422018535405177445341,31804660459599796858400197276113886,1012754769730916583053667481514328901229535,217631442927400352914775008,10973262587139491819096032550291913697477958625,123625019072069288980102912087125269474,304684285785520993182587875,25962128096456822802554303413787620,1125538956746035802450164574633931958349593800105303021,2466273990020272877568820812782,15091123008167146522075523541244911,123626804241077839695872008532623760368,473926371881774099594025969,479971000979847245467556850,470299594422930212069907443,493269185067674557594016756,478762075232299007497542645,470299594494996603274599414,475135297773455119973424119,67964554416604606183363023745420819425160864537593,15091162627084697228513195717696506,123628021304512022588186175183333792764,67965401899367327918399326068795279026128293075966,64482950115789701971442909307283068856018248491615335387110399]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3104287410396917091385916241043671384786979870546780212247531092363752654748017360689408936589525984605294090529743603452655962004809338250881677925725955317425968265120360515955807007144614740424490913459991176063362286241003810951911878997561547250039260597408867903596887380053894152123892073132276237793046117881347033566596288180535609895744323977014463138713147630034333995809313395321290458243526836927946386649373817441654100337523808016708043087749065674479495142980109619309830539680418275491928390884185973895591987622437045480949042927611823030183815877278405809746414392916192244216099374593555911480927621326868939876495972953151722698907648778743895959571209415421628612953806537574392597895328590971078574965825565767461319446460578925876460849332796984766490109299329365375161303570452397550900114757854216787713972863410649579069632849850456871551961800324564281282737881704300943029579788003357291327943690870644979170966815861159409980373370332746219482284545978572362293555382905816190020796372107246886571485032909495445051348314813902697844627095053974415949084447313406778462899878116538332124813357048271865087119574100184260937314325466754516930167453103657400555580070427065206890769774872701378351046089365800608570634775451618343290212075382639413205443725994667085533004823183564220679159928433953139096039258257832252488328002310202755905114469493234023345253302935316891243624009631094411515596509839804031108014200635998915032366009031269544696941090513514521009483982803483505648707458670909149366388016958169657415998582059585254446027110809486217674523052960841468513523775473172006279251508499936798391132988464456706648278419277846048949590518977208534082668999489324102492905195961310232218345351809596061588150399591941965904747332347980225462756137243173149277142015968367451601304018099739347687900728462602265271262077409533896215165278433491803169486086370748566862822249057075026497224831405203419658049786210841078589037208269462097172336737299466146666198194475186191594439191441044717621752926213094368793156878155304825134017150984295525071575774815215213434855091356048158048486580093026559224831141579102517761119111602512635322168515123440998008416590374162502691274641480596163863848865150779678284649992119014747692105248541772077359577435613302515554420289168179950337063806548438199430805951871162819798621227241437918931448894452164632076563251357953527971464107047464793110875051625176649471945871421640302213672899800138353614439890887451944746121899526207587021430710580574667818776721054163024621817930510085100003491150015092087255616231181446508318990717070286417596968231228364937133865494944410138494272895426234567072184100071323020347055700597835734528599023578910016623810630764233950962456463800111229725625155462666482438090014191853990300682602527770185756107131123050044120084038226313941028764302301313705620019828001181273981245971125170809235620388953104183956349421051596985317803021895198833327156981477540106898573393403506303979403977570059171671239672930489054057950801107435937730613099494013308133455128673902219875368423812113286393288631506427298797837185353712123877318416913606034890339082849162211016499671499075108388478442391508923326960702886705129208972057108904783946296537645953391414978369009792723119050234969794434993596663380434971628992156808723090694399129201480918717502273468883853680136779955927216148762734523765010364817661643131323366178004367933446448619152302343130971391498372827058260056014988988675725321055118699516139777177367674758809657239762450233873696891435505398046092885138034972246001229084392495440419889598021514761816754387165152353153869349429624916432167186731238382310121179206948966634549736375388064668873645057015490003922119438114108912945423756297303874450943340758252110246277414493826587127580573)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [7871453871556360103935902014870936956966507284290630458368,15091162641593873603720533023464449,15091123006959844268193740792929283,1682479650646559563940613754827086389615621,123628345892406039988923451807509158918,3882404841259740827436061072391,16771173154699394692529148158558567415144946698,123628508171475402130541597890008554508,123628021334218952768773451411726933006,123627291226918528204793380541644086287,13782873296102449316742738981953927910096411668,8296574195227413155301640477073919449840262166,117293802969997526601546309756686080473515557002264,1137511578159050561814545033555862273767404784795294746,18599834260979230348317324145848070723873840158,34156746505225290970786595963870239,28337333510322741615648,152215023827184312238058231641702210593,28272060612655277870682436681435080069649160014561878381547451086227676194,30830530399284500837718460707806243,287758586387105632583097381,1012763409550471420416395488981861707947046,297424236713100378507418663,123626804300519518043879131563403648040,2535609513881012512298602765357,2535607095586705483859915349038,75109576449606548619027552336482540595,30586943388243852857990029369285684,309513494891214673652784181,25962752060549764190501019967265848,3451251684643331180888854045787153207527138152231396975860840412781640,301057655846588688633404490,170161387127416214672880514907212946507,1393961414271566557490955809670140719340634,170161305453072089537470191610122542171,3050356800613450082207563684958,2099763938070932324591596903519,10385554461308428641178211251428451,295012731564574978445974628,14318091182861026305386321031659626693967780965,518642755003768170244349031,8296574192568307928551667445364760592991951977,2535607091896834189970325150826,25962752021863400093065534578924651,2535602258554342601146195549293,20771415987368700022588562333146222,2535592586705766480248910158976,37488323995253543345281,170161387127454904431232951523829685383,309522645665364093011074210,2436557382677474330521583983787,37783454024602115382505,170161387127416214672880550091585035508,2139382857244862179753859849469,1747775317402094981678620672753489199209727,93547211872539094914564175423226277314570747157773,297431321127621364546641167,24339961177118580614623372737944848,93547479546857567524520502967971803514645409242388,1393966071681263797019509451342907667455253,2535573241531181136991503686935,278084522940507660618636568,278084522940507656860540185,278084522940507664913603866,33945864616761186131227,36750202129710532730140,2466261898843615314612238228765,2387027691404330372971764718878,309522645737445873887747359,302267762221753456221330720,276876482852898336198139169,276876482906941517497277730,301058836402119036642303267,280504588657459513487662372,309522350535453520957971749,276871169560024179972152614,1238086333625758402057611091240,2971207224918288568648252923177,9817855003816565987177447614848298,24421288964529243737228144368983341,1219695636177917477948682073572731567021358,421286532471407620171940867840803354413875550229594144678125804847,8296568748050437619390043692347022682155687216,3451179274005771224448539589351861079277338871484375428727043796540721,164842852383184686497463024529152023858,16771837424427804387349957581197858424044166452,85080734004695224972493117330371517749,1293180502056077024341661092043865652791011653159001400,1260186368720299991406232543597680145438939037133741373,156867727846904408840717657774124080447,680641837828663489052670360903226650926401,39881383658228796870613430416479362375,2535609513881102610678624525649,1383056430065806722856459455547539241901394,170161873984532893266576529435173657939,309522645737439278428790100,30505942512520507894598563736067413,93547211562161029392378130639611159832523335933270,556773303957711676168945731573059457580204450793692529,170161386622325797869040726342818667894,20771713137714434443766769938931066,309521759915375184396983676,4561086906021574062066368564801313467351850249084279332238,10142274488417794773575698454846870,137389450483300101724539405138770974957989147221400,9318129662134026909516732920902403208756738674828273163673,1393956765706000319089577135116854759333278,19554560545250427503665770682719647,139216327524519212501093483155913740717749982698935,152369842249589689288236068738708906109408851566019,309518217960325056939204036,25962603507745050016945418124926405,309521759861331986184183238,123627372297111635915319885099685780936,18580866236196278456958032342228425,277154422952948685914143639314405400010,673527922471154457113404917280218121026239703222099426,36454369578419421519332,6277859094679745837507830325124883660777235202548105125356,7009693360240319339320945392720256175579538969856275135090610895817432107107478561875207861451504388420541951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 760326498142104270091829342566264462514356843041262125187086234885556550359327048024908530292448722572680066144353592306606346271197945003081550828258805362275561709772263716886432005560251163436515512994274592483040750035284023715423756717856184738666211887078913133763162351374174957970095439623479507958246014908170685964966528352355240671159274581779710216744810638491841654836572466828080883565211650667410146444833336325489955702724458419199524901709795543256582152441651455702049080266626710380976164561796196002715578185743377655497198740320817525061417671595159696089375768476887554021827188237748641853555321350215173986114860881555059376179410269439129107754841171366680369352640128848034949480947280913317168770120935379023609922883032986211391315724646108655988414835785935244423182884993788968776628038764087953690597043428162749341152531846366689613880682404107355139689720752295001172949581616072699460471783489776508122173616188997707431186091741237323101143107955818995667410688199899241909250860778298930137264876095697472436037439759080781062238948670943949758604212052260144577073899717461528010157679319138952092576848809916877363348973893784702789506780593015239765826458901648148931801617977143639779589412752999820629393184545383255106995269778432598458106232747609332457818206079175998728116189449783669708002638740641529037591933045451885200275099559087810182204611698703055516262861864403466139063046634592784607635807851614902019852758245137315903435610011138334694260255864032129238254501657132150432380761797116919059830507117483743120044467088086199876157780509907050812437717972313517714517124024707891804086106125207801235388891518425204636591728491375457149250986735104338495532285486811001009400146165613802028313268180434051700540139660901152165380641929028457551357765410021678350769185828953298518839961387057153787669132660844721830748693403189113701467367822546995955553820191766105826062735484891181527642966812557337109823742153390042949220352929166395840157103593538835254004749144317229500244673668870629910770123182488516047881443442105812151890006125538673056541090158784151906094208155394502402050225774793147353236071047936674100845054962581528022657701440694770548792361832805931453384210484691937013888036362794388465065334750885904362687815839653504082007657988547297836560425808514043786368315347555354076432054225459731603731431372077229077521797090516392956722216433922199840395629063514919204370862548059720026397774803882617635302907232960387059591538831399549121877334679308759764625031167331270326253833722841336894570417997599705895571313869411242467874715134709106049890649057245454137341931102902845348400636320246277490166963427964375592025956064737617053390345320875869620415008027616040202570109115338085593196539998709460157526030863840287500494300440754897443074281125443106002127837931420313406560530868813284282476597836924496072594943469146196381068954921464502089357514090977327591880101955975424361226700954522648849843470054853109688668678165957584941570085308103481602758911008535132161105257792515662247326762958672202884985856302288885760782375814526025583626914128262983496261815283566313458018744352499043138048867678086023893174752322725304893977848258805269778642751186011156721798722959997962584317182384067853744625087001641049920694785207409808744029903290897054847307781767292)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51428221703616477900864146023423195505517863280911519344533187,33832178438796863478068328027954884,14318091169567123229879875365145215125485821650,18599834247685002873054733273493700534634061530,526612886539798995745485129948030778264626997700460711261865549618,3783299521305122719464814518068,421300193136730744299998216773837260655081271749163154309345746747,64283799428888764601441656207527508246185985454218978918702911,20771653708129330714983746105253698,309522645683327904588472131,170161387176930189171688992230809018182,2109674711054545217241829154631,2416750341606096287780224245577,19311171596153290128352622249680716,162184964348604985937669212580059291469,309521760077478384851754831,33945864616761186131796,309520579377813059704037216,309520579377813059704201058,276871464707900769067409252,36750364191115850882918,36454369578419421519721,6277841113823183662619834940656415761307910317205093654417,1344956104625837779763355548400359095213979,282920816586834129792606109,305893801954967176964022176,20527878483044863646729603318095838,51428221700629897699156007572731755337402746899919101012254701,421298987810732613028825598476853462529707568155280208639837904886,36454117370227918184441,28272060612655277870682436681435080069649160014561878381547448886667550714,3451279650386737410483170477289155031295841613733064769812191765635070,162184964348604982542909784078220599295]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 28234204411108333559979438867151164188522814423634612075264387662547537958628383884379879205225676545104897989537905163980247382786234664637276356731802238287953017636080734172659530180541332117370632035658606560626445801978988983056963056624277853062040291128784883612184483046599116487676736653401165480909585330871028389590469731066237695922318482918084616884375407664502282328341004750267330072815865975085977572906727184174705112800016140567108990550654034617487859000779538872719114746090037419791914162886717879912450519529194542094741425821612344004786435692438429616353548989127856259886897594880099954243319929262064182961896225474279514332821534208713706357785676311661657925011669329548783692715526045520993489635889387480564994396119840025860293539592199308795761062629647949027830356362503712158875444612759730019280849815425623356150355479225950441074381287440732552895495749550959505027562882441013320404016613242837006026261826169308951730503465955262146945405537704378416249144529535769154812541180395722506761028045655538012770888373352183355497243817401900999613396897893399930017605456153625821639772339851236785010115576176899075215089101296553488879414804684158092911039248031342306882463421081306252632262958084660688497563215816415076529409230419521926147837821593275717067231716359729660547116053755450682713382357806163254354589607760065438273299517081801857787907992930999715529542534013776986632505565165619738362596810258944309926080535726989614445780205980057064715512799141074587327464521337595631020544237381057898167477563940337774502568256861419282138494821278671783856034174747846752106852996205405071770641004069686305334014251771740003625101733842184362090497723397577550042904833292129987607238060853426072866370127406692900899266603276275982237568722575989673332684037050190438436742404750219822253254897951139884829895106320196278694862056980261199642249497721099504050929314790117585697950612727011422952635527443522397829648830558832818877495744926590578915253747396974757474581153457095215276407375923456729966763243316621594573385802710649211362745733938185283643812823141201411696743601032381742466106160803665597012481655506924381491522832591529389621360774377404508026261731228623999328232695411643450505234396476892301680562292064435516678489668934742246731264193666282391946804329734128781521722332452456440788542942251401456102850255071669005168330194920138687720448445859872642757859928087960113899844150072907281567358302904608819191062433050800941901301388744713850064892359960858741000862193719188763533340648854073457615855485703204519973141186679222629509560390728863020578497463217083934821960061946102199674676407772086293647168934965075490493470848045080470332728303946369446452340010896173739407723854035176300998363684098745335703337685298004773861663437799440690593203082121577797312209043607262840950371992919155019368)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [309521760077504773130821704,307100218098457712105693261,766338026589744099440897819904340543436945929845121102,1677075682668208464557948565369922405441619,6277841113823183662619834940656430267384637935041647485039,766338026723564906180752791187508261625387550569177200,34536232493510022733940,766340221563206829940380081576651560737839001678291068,20771653705711035651255999131361409,10304662526724178028491842681872515,305895277352188715722416261,305892768648998296548614280,170161711735163218524571447126386352265,301058098604442270134247562,305893211515041630182514827,2317690958323325848151220101260,84416120086082913803342902408424956046,3451179274005771224448539633964243172564287713165405934250803886071951,86239034614556544972368269260541578619892933238929,170161387157184810844229626949640462485,309522645683385090199986327,25962128094038380723412692691296408,85080896392775852466333774888106893468,2535592584787124941598073856158,2971186667128732985179490132129,2505873561068372577633028612259,301056475002731208518738087,272037975092747905303879853,276875449727126210991497390,696981374102783342633197795423546388783279,137389450483300101724628547701932385262605211836595,10750244246118282175332815113820620463017894076,162185370066125327062785823307210760384,1214273717129994324114192193301657101279425,20771653708129330769009348372996292,2466253435772366088455050830021,20203726411631174452470423276560584,301056917940763958685016268,32690121948431414827484612198334686667947723265272247265186325819657756883,301056475002671826032468180,2535607094258197599580034998485,170161387176995478250344712990541816022,20771653702079831099939616980803803,1238070616261937829774353146076,20771653702081897495618819026919649,307100218566832089459204325,138850952104291468449792486468235191284780033188073,138255939232536870584416698647663911147,19554471391804572695708851207872751,37192094951266923749618,270832296386551579215208691,353934872533978300488123161896154944905460,9168649468946111891971136759832821,291386101679666080086040823,1393956766030548583309242237234164732338428,25680461931753281724670,309522645683349901532930303,20771653708128592628973244251971842,282921849910747035141480708,20771653687573016412469246237155591,20771653687574787299900322354110730,20771653687570064807310058019692813,20771653709336484944526579567763726,297423793991242603572076815,301056475146855192687616272,170161873994417072833907233992140988690,142243623358562666810177155021781410067,19148892559436278196886993324810518,20041288866599567211797251016696087,278086146560290305817256216,67965535818194665686339812918123678919777036575013,137394892180912574028146827143868841724431773245734,11419310159546394814812980957511595932056887594,257528651251766743118192940,9318494848278942202389406429819447171357968758594423300403,7577214727710287947110627169206022328346297324147181920565,14318407026049968437385424629192519801647046968,3050424504739119251528302043450,306089561784857590974300532412446195938145918698665827141965062491,23204334446100956482164211436691805,319166599413371540810637662,696978713618045688164392671673345446289761,276876482798848541182435682,35450739635292867769319079337669546387998101202565005735446098521584476527,14318407036684603828876869458523040495712248179,20528284579370858365524945493893496,224884112257237610619806073,153831343903270100692453368379086699705958868361607,1125538956746035802450164297335363158424412221627572617,14318407021396939443587215975084964574723219850,556773303957711676168945731573059605154157040470204811,1393962083591657975272223380806298377200014,309522350517445710927602063,152877447324841993793407611501339812240,162184477570773288781391493674276037010,18662085013551253622964439882736021,93547211573088617533038204943818782040699392270745,33751197367694818747144025395962266,2535592584787016844212437557659,960870833930219747226005060645007326718201261741351333,51426578670826125509270126133462063602299836225366476207202731,205376111180572908448973145806877761971,8296574195225465845906865484265242092154692022,2270487580685941199787120872969363383951808,556773669333425941110826414530845946087601515151892930,3050356800613450082211859145155,1350391979025173946753521152012479045607876,2466267943767645179543205781957,3451189147636084762113072541551117109397732559418213121620356348813770,421299789931006000292528923606843848989711142971067956746312262092,1742350739330183676772484214919250819457487,1393962083348110543250294253484685244834259,1393966071681323238699923187432062581547484,256319724116916280368996829,1393966071681323238699628039599458780783074,25962742190879372964783418978607587,93547434923587769346561416137597861629803949269476,37364056048395594603290292549517828466476279635496800849797621,2535602258554342601150491009526,170161387127454905317163062420592992767]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 51098546415557378551950082234936176870332831945029393177797957922611277400434063211650787287218353612466381489695153446251619850977675633450578919668105735750452941235140774137670549501360243490488604137747462207862136320811350182762078934012215126335801361113762337632965752872300366629966662837314406255179788208550004492961078240092078197155841005154002045746610677058538046560287057100023107087716912875982732193103967371752234762549815166921383837868133442843795917441212032032726609692773533456486805795711560874950415618241621719280094988975003173523717576712347575314318763852555664793797921611924669009497863782778173849157186784240270396484967958633621967527351061157929184989826080012013158369503102921260251955421386969364577752980484014534129096554156712996783432399190791186343593021828124584077535835772235475045231650206512867905845806959513774437531198291527410144820389027666207169022346474606537889189499221761146107689527894679068017622154101799380641862625374601001238080060426718676447430469155796172182716197144666352081523346192914796346438547714340861940519357012976893479503612115547092120602234179724479768666601291076503568653513477126059236249334734654339855381741948076022218969958184307911808850595217869328387625716564303024419577605689910984928426130384761248613118009976264988833842012314318162707773094624073886378541311479258645933608886001694468245680893464898827910100211966853391226057059169835846782549463425294115271914278539647036379268884631710248555284290311156873589551583272870430623853370720750288904234810684291875285114982099936777626425664602084043954764264248368585009171344967236554887642267236039259676206702216813612335967840124284567404905651212195065433228994241390859475753690792239587261330361741905376327141573026170136269899073475504448963495270918488031538294694121297604032329596247932427660465458528962235993192834055232092165304327909572454243887994322337660149635953888232866337667331206626888115559314228625292903971929340314398741673160575659704831204015856708818037722996703765326146805456289388562363178236709962056098249260957536206833884755720227093288011718545175376945637358108341489311476767229376105652472124376640170727640455200435175573574733257973758702952566155539489176404664369743687691032028727147313890710355075119373419345625518245419224712770194228362382036194153264495018018037834876020116123115729360005751656808331234606872444701108333700980544292653155258201405358538225084054589350105253351273149073430537733953691561033434098756590190217536943915684257673909050550218858095858722587854418928573699160178730687810182070542741755899243598526651539387519667586328470385263389534722425305121921390798494377005155316222363461564243801632984461755654018011950863390443481778017147723928228925342708850800206842104560140016798873364187899545465263269480296866376511024224215556460834673966943313798410529948850484751532612018618922769117308708185781112318563639640282662159038298984923590856753810178439544645099954442764543308046891168589237981365139744478264442086739766147969664850934130623531483995858795196708447651997826910786659374372791279253125542295731250745311369909966700179492218219800901617075483261286164768146918256960830656590345183118934644593753232892704642004461527787729019354901435457008436151574083075992854)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [16876945707096785960011804034146829,11419353720341902069098750692920401317879783960,20771653705711036353821947369169513,6277847119135150946104483451794903789340601642223492440924,83085512767594247349213178063123260263,1393966071437904593544525003232667315807097,25962128094038380723412692422665086,4561041998095165356846959539726152270616994650831828067260,6277847119135284946580312067525466683951614040416592372701,6277847119135150967884549020266124176394179145182232224736,6277847119135150946104483451864241734594539133998086792165,3451291181574698083947755218309904366360292918283726185521120832922616,760338927877562062486605800892166019635671203857605627,4708383074843968393444697818112503593192011060421212283903]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 625932307950153437816644235620134973979118674673530716539942220364969702071266396055708500964729086516151113858469709314475957921028764797319629474499398343501884431276193973581888175105955468298615727681880094799246756801896271311633627510161516629390119319437572240598164871664967116744473215717674387947942338920508736114826366125606285396436740144487018264059710168710329461585782105375627907890907457328347328540958442547899633664694754421945765355239976237786643525912560498174777650447755124994495659126158229559077617608784831010896655361846291518874828017807644802726986290066068805404118267946239547021437215921059381033293092072385254109749912124169726433269123597981989875719831725540911680260841874248434147130344630096364322513093417975528971270048191155689839751417137000043511930951826996783258094930164492989724711437007743516763786704401106564769627079562391721879017192474664039289410327541821374244137260587667747154439511470559392285649736344608755314383774980341471352392373530912916321246162917115063644431083101169280347505044449631821017357374824184979924463643706522251347076441678586982784456177853171412806880878568938553727126897349750114313767330512012550742031244541294606434010642452203879139833704701683186969625842513050235906396907916805055460002690033832299750458660589111207140978077374313227646307912374041110481578962611983520766757305530521467588879323307529621997529182564745885087669500935392533182909432543927528565988975411427350830844713941227638742686575172679934151112284641388533201596824694515177149523727843351362285741676640807958306292213413842089102596481877782381451542715100965369527423766464488703885994313209179469715505535586980875043660534769360206155921295390859120520965227070274875816147592239653196787787848234816553169377402824364762630779440118286976395665052215100823590110943797034339764379059542464832334237593877086138302562856124624982572574988164335867945167239840128792822030473877762948283080801151539386058864052786437145554729688318434867728076864914547373935008812029107957561455609941458130373138520956986147877569247879998715376539375065872241923959817477962244457889566269966581999056431839791223428860243973836300036209796116222700697407914128849147552888562984478731382226093400384004230054423384543441223998911681881411089970223099763954728314985422340940534861016066153904272497855045868288647179446777184918878611846679391550009312053233431365146831252273712031678109087599344660762156179587182628114336005908043996318794817696472394890180670217203500393733338968885742093807954054599451227700781869270380460453542347887574725458085903172869250857564903480739130131987112256224902138459374704009287010134707158392884469187904505840370013092465319342553515478298899539578388067187692628921934766408891438244819722076331883303639208284630986678354824127978404483110086708246965285685008)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766338759660052605725644952611682590283280112514540743,19554540751509311605365938350531784,3763492480381408793662777599178,309522645737428285728433360,282921259470821488359974097,766338759659878381153781432118389342484275047190275521,1393962083835076601077429068935631407490500,170161873905260001530058214663597663688,2535573241531253212178801403337,10304702155311216668300309454005708,36454117244881982006734,170161711735163219262189078872164476367,696981373615975814883241521659121436206544,2052706865856540583170561124213031728621009,170161873905299901394767790654713832914,304677201370999965267437011,1393966071437746090070946355379199031453140,304677201370747074371823061,2535609512110035013629060326871,7577214727710287941650156371654918058301738377615756010971,14318091180867265520645646025446458481194608102,153836785600885231371071275820128882020984248641000,1188395224249248959134033807625030296702970102860260846,170161873984518387189884982184059414008,1355837829613103194455471612797547043431930,84416120056309486946716135049552242171,13782873298096615957748555278806901140638443006,132938216052067610376598092084389160447]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14601687771127336191319426752125657881016195846882078948949662622385377877435757713493329423029812997554681766915265680452007804878933810396132748540217175999997408464376958471895309889030252579154141358429988109014507010279969018776601333714915003413562747679593309065384324936324820344170518272548523967826862617849256302903867360664308478991147767492035615413000890040459915953069850650205353474821834377893430417233233459322134315118921490699316730456141986471396773103088406977641406925532252928400928177717127083066898341123648117540334079804468772596773492842899337072307156099186261197542025233585304440660846463912496145335704253415940399844408534011333875674527901533991552631124002479911884178539226941323940922988104498425048181600237799010912040966346214111811258939400267838428244236960584067225344537804591414978852598416897036234581761698184927699516204137308727063647504650479351877556065363129428496772523418636766103411834493442535956757829614464287972584633342072731263939939313236557441235136118055354165346837777439279642254048020948528256684101513251755108351104058304331677019943353533514094803768741603288213262586040791763493298473855133691529806741496806545360033034269689369406742579181363922222246349394503504576849112146583915305098094704283077123684874130290461950610865253528023425544529241709311031720392178969693763629943499436039392016089804838097156588337176388283318869039421402357189964441019292520862589171137296488696374944712750328100497951302886111482656442757113403257240311361534258243926360466602134342147395078286876609749973898324449016495517882398106241563687416186589132017223048346334849224738746964302189879214368227852826146948481056185551324609214151200469128993094102021872821679900795036640134565427174888113665092327768956321553333596367500591720403711787579904654724803957625337396341437360781668275823580205668287643316636090305575677233214410207853007974414665834228798281342661081729401399410321376635559258163777062564139979593059652900709900397360810993546389506617210604772316437122601907408951109054639301579801565997272519811465628887999836214837293364531019316014779053658115621398284304063378415416244281688777478965316833128308350927776407259558767300894609298789306148130048308826745854634339657421917512267833709862599776267309032001729870489050372886535808021115853038789109492776180985884290112163165136910862926276684762304080988988048507550006055578749753981288647309485312964184064901910510324178594416198232549338759880193344826642397834320136366845156149366638508563612031099349349760327458691889072930068568665046099373627353169985237509516747189948203976448041015530139159945941686809998890059027895481547209488151322499753776088091683071272018346695895837716991132961274514599242349837855948591658514259270279406518854408296551751135561392874677784099172334580010109)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [132938216052067610376147694732619621889,165507466361258009529115832390023718406,1355837163701031087363828253761392820954633,766338757518985062029273139310571563845098307759416842,257528651251775539211216396,1012765404690846372334294568327643224909325,286549217377170893139944976,272039156062743549515212305,252695752310735392380626450,20771713137711483451103717107770899,304684285785468187633427988,214005550966275606895306261,281713662087026933195384342,20771544757311302040421712097256985,20771524945434970195878797012444698,20771544757314844211622621772326427,233350135129738505845810716,301056917940702366169638429,308311357527462354112816670,308311358410192070333244959,308311358338134476295317024,281713809678963120021513761,305893211514971241574114851,281713514026654782403192356,272039155990685955477284390,766338758946232754735233020368857533294593444142163495,272039155720379817881577000,233350135129672535148144170,224886326190768026818520619,18256080247588763238487185556317741,37192905946661630944814,252692947072462932190701104,2525681811507571393672951703089,163513867845643278403989547136925378098,20771713111114525105757118049101363,20771544719831354825190283891516980,1393966071762353822565031447421698667521589,156867971265543507802662507575773046327,20203696699860567391509100359099960,20771713132875779560151253040047673,20771713137705137104585426915370555,20771653708127116403054170357966396,170159439808144518242631556600222787135,2003710197409620031597430720628408169866816,170156843362576997893952814618947429953,2287990064064126699560773690946,170159439808130008918718502450570798659,1393964740505938766761667557700665983444548,20771713134078359645741539391252037,51427804813938046750243240525386918740979439503844303055889990,170159439540716826250904467627168310855,163513867845643278403989547136925378120,170161874024153024465523142975064712777,93547211573088617533038204943818782040699392271946,170161874024132473169311512465705346635,20771713129249887617084895658845772,20771515041914655912825602703173198,162184396411409803907929569744517932623,18986494609139425121242683493131856,766340221563206821964687578399093117353464996958742097,1393953442635971234255861732100035053430354,162184964348595311136352829652300801619,286549217611358073763210837,301056917670486388527408726,11419353714359808091438237861926551725435954775,170161873855775046268831215235362530917,18824344281917986249016218195142246,170161873746816973651933073543383557735,20771693327044077426245819806066289,304682366459228466641184385,170161387176995477954890477252877559426,20771544752475156040105426369193604,281713514260841963026458246,308308849310788272138167962,162184964348604983133475821400557954721,51428270668630285021948821997239054930047111526295231664269104,285340734711847585269065524,766340951154087260692549079615459663640921998817011684,162184396351992309980552045510449244137,18824344281914001662184721965983728,28272060612655277870682436681345860755301506446587903873157390105653848055,305894244352561382026782712,6277865080623292663578779569431954568960788614262482577404,766340949726839567986589198557173694191426862434265087]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 881747959181098204147807220126002518176516806981652432683271567043711356448296982944253532281202562472164990944487513243679154581212492028624975693555271299700350346776274971836318412161927329649510674234660298297587248618861056837518059065547747230696602797025004427332660565156601977104567934505211873932839390192776013918627180405916519172163355662444840696226937874453950389442124435774019232521180478108106134119208100735722315725179762243138945146815814986622471018824587193549234613003807516460970336426903433918062250441099574236889086217348679520521210796252625565352636463912783007244210826403576680865686476541324807236763763129261326633231992267769051079400754328618147565290134747805503808610205062937634357948690491885520212522355555931570191495007537840284122639967264103463361548079172817415660181358198724030556841467673839228110196130110657996549265552320930210221093939133194095522082629943015522860297413446323089081559631839671439001135536848384819047669589576354067142027374597259827139377003038404822322259085595219862355986182454011037143293988524053656723987090817389766849441468371539048369120627628694603968675192680068007700999528220591234650699526965855167049803423257720854605261268816505225030613938330920206864819381767156527269726114644280983833801607832785344351619583108474381720368778875958029115813298845128676487945896662023762989957353417999477504915075092733652379585276564044535969857574389589425600430657894686800188218801948685433955369539272554358884277146297153795800020451399117604309081257815138256747782634874838895101958937295211221900203441094615283207700202918921653706314547923911072841621513403475830287104331000613187642555128895787228139851002693412846335723881225624021573253749129764616372513923169376203994525454643468684139051858600535004947134635866967326437236591605031028893891289590539017328122668836773941339242306764200588675795096302319746332409072448405002889440430979808657245808566585014724127678809681486531555599233973385659627890635508128302225923843589757523038096940461998323621454141145590180418378667340197922488902150617173749029143899153342398693051178913016939530527082230444235506882727266841330809209574397513745355301117881961080910759256060698782268776837631396251671739941927015164798372600383398165072271200313097913002969001050272888367243984661799650740900623613743930947385689992512618245206725476815103397985854680325693939289012319156575494025263930429149178852187815644594484269464911546400343721129965702709772197043302499329092280353194101118650299188532657191216110985802055123520517276924428301743373414886586908569915316343718341153375110792245689615249860705026946981462681422742444531024985930432402315753145737967706903538664164718484842992345564020526429676104434586580332925440303342728107962853510805269710724251348750675774921437051271551280922020975294357021180369196230962523157159006073799437713474384609996725500220193785167141116103210616875281350326247073937052262552708344429389634161590163718920718060803713142936097388023522862312675452284944963351982516515066752151525473030537105953976413182993136553701237191476719049457468745517965468823085551432179644538433976385857453289465955209715626237033408199631709009953153298996909983945894360900704495497346545356529496932500241)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [766340949593018761246734227274013059552709546178029571,93547479198366548003751736727783806505765079132166,35340392537372071186059977917364851033281455278192700917200314736517097486,6277859087005077969545912016100594150110126538267408247195,6277865082450169710242408217166699160482143921816682670518,6277859072755303184754893664830646906165178374035856468416,6277859072755303184754893664909931889226000281726855981525,20771693301656339453809718179211735,6277859095043336974865878066220860730049683146375037233653,85080896392741996492780444898810440183,125838018458874021271496742579505492036027827084286495964169811075760960426658982884977151]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 491987815933367594236940827149685631349041727251799522355825351753833419760725764734447713002815137489105206190841463566984048878940337539460168313996783233033774857945137120376587147528835761173505545698139798460608491240178257997391167926416125827675039749592040249949112640320901136326256543781193013807081047890512191126265614278098667678020662902162625201209270276234564667752271076434846209409648311840926114539427553243588212732003746515935063075742282906069332554356086439424849745693755791334675214561218884451624685552552776918191885974438331324765042753668347251168624886108231710951078759513021954541445372153440038653226963425451889302835228667960866035266455853825985788276387207062179148070479023593121562022998877939070892612679535783367914215838656941478492087266390873257578342606519025580544307702661609874985165250518626454655305120179621689671170263237506156896127270724736557241209149609724656544237265409858698982048156288273677599509134201513246823597089530139087386147583952571259033436359751041384881103572943324324728063232973678789538780804831296681779713270585737114548905375899222764460492642735651697496345149317260188665712251530461056422554978945306845061884713551112837311916553130894377202302917126879628676708016832815315176123842795784655409175495390394028126757834653692140669801153568520683947096796794295061544233860778533301809327525508180166460271199355098852705426754217288077674967214458491917580076038517461521003879678393010341990379590356391047822347218045652469117056143662062851535645791921295867702469246076675513362417101358146245767231788698115552972594807046747249199494285960503733459433884473833333980983522574879527131672691506837663851809754645761664025195477848848066267027926900898530547396026666241279510149004698162801323958982370634171707073545635352992581746998184933805533346271719601883852393867056932919892844884084219853690803051939441492265649957754483936939212951558610819721527488794563186152679715736078650241525118529728441613546282086220164895382787098973426716782777280784879417551743805019072841921799851885560613806711586695022178572150216121354472856084767854062817702539630465992227596340227688659504268799770663671783322505317101033803190301498207962153614269733933378473941151351126009186040900672261764709426560324250669247128527543209006909007568463589043902156605442092449267887999187494931992766240915025143781844314463508742863047479893067058433848344676055788269632974610114692588225975397950395394393380446228812857619989774348716272614542370295734299555191190429062139347289352106257128310527853552833974066173013458918230442692083508770828107745051007664317581193785725808488053742507635574240969805749984186534595780289837299053092178054608284559811793248869136347322943782004047216928622)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [766340218842200095795275105570147327412732702496172606,20528284579370858311422366137002560,6277787237026825096214658280018741299324854106278654683811,252570520524683824658110281967652907684,6277847114749040364121931821065365746498700271781999323849,152214780725473571546127074272843999952,25962752021863400093065538874387153,6277787237026825096221969764162304068085960307211242875704,51427829324880292412226060675538263374640757163952526253665112,75533640903710167286225783876145421408078355620018318487497567,4327492736654639850867123092912959472652422771368680823063965406112692,421296576962163823067171446308749614790729965525621542624966257660,696981372966730681650517068000627654667263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7252966670275701099494939780671582426259249918652470348103372003883770410189826160019027255764837216013159391532210021819164149380517492540152714407473427577436316032839542382119043798225129060056734907438489386666911470055806411487041623269403125890372100300540988153216440675775947883185235082295252847184260259620897045597409775425258850695650009267513636241824768248924600710866033213178637493969774327613663391099103181395435242560995264458387306659437864087225747820244288351717515582200936476785145971588236630138375733613301939860684821872402183235286240371676789505597544335206755527250698089437619890171213168988856611063074785107267568014809001693137567260731769633630476164783688313963619823378971045393391792186941513750255138504067134121250984146359806379629607329769542683050714562066159551462176674008002963098230443013317874990308257808386802761013557300488469607293081692951493117701449800489094782616971222382977942431493861669080583578688132932798062485464731946602698550353188356144669338639176946260229954103801324755768839213434134854645161890273695897711127053339577559831740693792978866759689376464801918811018342914536138386692545545895618777712908393195669957634671019234572765608284078557570680407342887051870040440552639404738460082431165355278863116728781721495082233561283575251801378371343110014314015634769587854303594254082702763931371259446372648672505986111984340754467276349290846871240857514047864892108963881678588299699888646211411311316275251081510432495801121558237837580558318623376889288049222467854779258927474153930799276495381870898248328890347660618488851078041646063487994728772823395166242373831992908237140576479591677824194932277793007750613783404178259076365481619169537122758128575203134466079498465623599653419692179880803898290531554740034281854965666614311099255359601300858352670287456339673440102627538697615528268987037772603707376890363734617098901763908309490020573413530884070353607910712997415928404783078552242830402330057148630709830568717418276832322643894844416566688552179997636940221513076949128736132699316528050442024146441289963992373213159186826214656513246211177208801415817546959450659636130398921488087015228729267271966042411285668658238644376757607670213681948302436988514395497283493104285585316725826093885102224700752050130658006751240247577296397087040301061694844864762591621595565904244834304815535788819585827286748685029588679064823261779517510517510526679711762786134306288955269615708917753225574805985296857906415176573277610210608123605784364131834026633208714884712798687571050072701764150650646708861456732485387186679193106574808108970899752560024576427076470728667708241458087227617381408907789369791209407261102740610898299098648859190757308457938110720861327145304394707766397)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93544535483664793290244758617272815627883353779549,421299990724701746704483032298219833909751307655114522142763691368,3451248393634118446788436110636848632969338173278786753056814170156396,421287135146778903873534356038530013998535307903643348442624601473,3451291181573422930922502966461464780644226973687008475173956581338537,6277847114749040364121931821065308925952070626497245490663,20771653682733328457010450182974953,51428270755453712924686586373701438758464881883969592092274167,8478213114088039323590353069941999068776661218394480619334061512237959332551892133488555317308927]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 386089318762907292284695465236697286147924076457723181272803014882593060591806408373895043464013703221420316218660414229784811717458201845342670155242728531146458147884550262242644251100963698563051502679484192471906699082450844209298494020006130218399099247562182737388069080865015470535730969563496944627611278652407302803887169614249168685956728785297839421394891169753575783072057515695146066902870583454273094112759578446570078806096983112580721425819196046946091340497362146768440259622646426576492657869536819752209722260630719012257637097842466678961369095407814853546803738726953291400032034487642419759403990543318315953564486104723080110079742663441608910897381526995142814939558542559569013619078794544755883555513672884589439039852589414711191483803319832393326585579715736184749753282086835309654383568128841314151492406443578725611089577389213891213632290190811004504835205733791606955174078002047741491951130482095713229533358754859158228117324498805225240341179574054095872699244427076809281743819380232535574330986511226660156307303980552148322086677478167130495092003309110990017701820343162592360184813485290477921055745173231261242645770982210935047352961347626903137453789295310265915547791779862484922273218462701763047690533047728742636259154201067656208331861519303491953202790236350016060778816775872491187817735811883468939186084270971265894780842138822152855336213815756055477851732463444685822256811543291659457534867197687020021886301423314601549170479303600048236380992016689302057200513660610083854042881324147912510773138192117322407223918400472831700983154104250042350060090463643561151756737594787703834906414032876109879215735070724851772926088776457959604145714212107090185968293779543252762253153754002920020792262046924195313116418278177235992368145600696676650764567163409628950563072103498506831150706024297992213088100346777428519054455079181501586953391557955991048177208792295980992259959963789239902749345431284381394002607531075849486647531293683027389698437555783842346345689221213195322052859159744082819847046195579320331346910903031809626100002635061632121499178706607297686266348800481499671231853325650246445683120111360737254273348669446139165060880921952215511838642382340857766784669989107251756423307452542351733733460329623730858954290666492887576591886890206151546229727030097898156075595056413716190554342601838345168796020477250258581194535670136832664392328644280748060025337336695398969533340132235006160622499467421590739935665771962779577417840299555456254980269582166941462659417724554771508547538214021129789789369217715575806304802476117691991932426716847440325648673181823098670480612252455368238272926190935970202621534594931632471937507001546752277876727822230013762880417108607823709534400643349794637130560)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [170161387176995477659796679057640828716,29856974740725743968921741038104365,11419027014705997698393054296242663841185705774,20771653705709264763824923014410034,18580935525779334989997342729711411,2535602256783455176665534902069,163511271291121320776638013002364038966,93547345589902652707847596453503041514112848146235,170159439808148143839498746784986771261,165507466272098521406699290732642774846,18662085013551253622911660908687168,10142403245062212829655950536355652,11419010679158299962188073949795676999828942661,1176139493212037335280343364669752785841990,20203548139802003116344940429127495,165507466044312718032098925275858677576,2292265652168841632860705064241225270603594,11419010679158299962188082656658879790737305481,766318296317640133581947099654348103735671771429646233,766318296317640132251502070159105957165904879223615443,2282725268539592216530396833932528024580823558691544886326695795654636433069322198,6277679483434107963408293372917356719154468869957230047221,1897367386306409585095199102526973906496444726778560118235691191123708779330023419,90621710631300122260308038346459721467630443081727]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 99423875723808106445926579982316032413356173392050109158641180144756394580200119141383584505322925204499561287559643899575887731507200383874493477119298699359666192060084268702304874329611056439026243985175727423845996962722056572861021956826895393821104142061897650768904088797907833368456852572942990652995760646575399432958507275096854460882120732215623395935254250877211087776290143948628411304683192807644102157180517812214144921158715866933577077445191417673430570619122642740577265838344088262846299281372228170491782292275028905697927613744131637047731719432433570618692353130169189024599583068660600420115099387858167895631635575370123950085912429316408324497893897039084402617381830003331204428365848222017862458301644835074148080855880448060075623649925227621469165649106768394095045649677727928375825730619853663058271251256821620388861092837831622438329103666280820682971526140123685455383226163695205414446441322355896189125114294129842335298975110229801982272130800872903560642881695433533305392555585836370934815384944885426537546816590146231260485788791004061835201561458023536753495449770754237308337831955537093525884352999262421187131829726000911231418940416903611864282348439360244265823362207537815573033054147607753024599103828508691586487276489931223249780638331449198665596437086644148836566657270736517786729009612200946834182393818909385382461077475233075360656423944793542063721661624495258543699712689841959435955371159716739855646847767930420293003157008077364947177401998681968869665445072610785643102474892979624178474712750354959453513979303619941372490907131969305013580853866917071854824370489992530998264066789648793077245775218310796965001769114045565522764421400452532393974913779901004526548094945015451652083765746274503347963679731566464583720772879951674755384975871471423249966682315798513196979790219249783757851948183799126566412583252285828975243757110950500927327670397128861835936889400433312958549946492760241486761534202817721223798353658101301909638850898570389978040323926618625695115373892983452819354267672115962213305737742905289730431161949817161464263152885655397450726351484541777695197437920175358041757025354229636658550504164863322078687929255807033562808674465085762380092180741073445526644867511378497414967162347137432180640077344417320101519240541666844333817009299037217008498391377470793499246134891609390050955055836825516436059487072408862143270310766091514678255941844454572631378864685357168209826729058771430524554947816382280989350913767381842182900268453183556131719398149766747648660203437749381776563101741707404431773937957901317834470830591779747011404380479493956879427227525998691230647991621720636791017587629343310493740271447885752577675168567590388391372636512182215514787526560070041903146535175144361350409326645959585106366792180679306214514501759918320841065441832244792289004633478182565)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93544535483664793777131582241542670227116129562669,372361697308262978403545145,16227809576668409469744587881656379,123628346011267627605947015449157611582,1012765404690846332433987046804297272307775,1682479650403140938137621748044197912686656,628634167548940305137362477535566092803407021723518397004041728067,36454117370227918188613,233350873161648636757356619,6277769288691841319138835488604629739224467233921729605717,766316834682181986633685211143085768230028562734035036,766316834682181986633685211181776264488217342333202525,766316834682181986633684527788092905826383287068176479,766316834682181986633684527788093201046363650497425504,766316834682181986633685211181775674192406983627550817,76737569280876502091963193058540693652213092442048511023034466,5149771100560918979685273415976805273267572473660582387426127816994915,626988662991619099095207508353008985687297216683911553330869219428,3855693660537688269541256691794395883670752727911316474265668803833957,346499914115839568299464424795983226534635574656396054036839394960721795395719,19797810808792586242798434597548175,421299188138418003394134674110811146868424167651655120742444740789,628634168407158763033673077928860286130010920752931355813133725880,3451282950034149492565454503025490201136477867908292598467021050785982,93544535483664793290244775549317839956996267487570,93544535483664793290244775550350857625124002378075,93544535483664793290244775541201182477178354577799,1897360149300845737743234111134990339623688534973089818328388508931224463131947519]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 326627679719255250142492607921528477209652560001812929214647247402989811179063358324160181211000907241100136480110903700128045085469740559997234561922362978090797293042370362448231910828368174359415926512851653038932888662172998538129131610919635761064245224728513706929940704451405322351571252204138158991846130055900573495360905983828389269659031380784472590253413413916686439030800058951888348003059923821890568746877748286933378438243618284601461637742562716812087978470142719705251815619874943903006299572063755400899039525186710136607953800087541183285492785142181050345074130304816840914855705778120007140762159030205349638097331486003397507240741506173097080127239637029499830944024008837753188819068741908732258810019211368559370139823461533073794594617086605432336670296052579241826619676263486864938364332632306082033675912033231732502547798096064376152716155622333441589990240881035399419784614762769674762845426981530612007919860228302173326983169565525854449018279309794347843673906457063104916480253666878607828791733966596612741618312302528410185889573290813080001335857608727677542206472696938479424296993527140888309708523286848507056303608087242417513610864174080440290054674731976103638290596383139728198169814043998424951325160366720473641450441122087872829674762594279152679392886693902966756801582374583969790171619284441511173550784786323413171856665496614697587542560369423293908745734166519405507347055143344844335988701825161743929754985480580870169428158710189042194914675215578516375109325850377773070579833915058479088028634694841202678646239303733848690231274001462773646559767240280430194300845781328204662671300202715975378966046142980009121752190006110251591156705759146916813031810860573259074922037460318468034042741722024504874670358550295970451593224163642471974841945072126880436564061005691688255733450848701643342200599364044802589722316076839901894013602235337911100499699011950613688967970485842516255590668746218678988520408676321140518590168716699139569938266593279946958788516968553793170632637893015218365994358794766740981460844315917794540038967016476117713408864760525753960832977232553662592087060965633703300532017839308556751396481998199949709025009973415215574901259715824790024273637010850045959033320793712113645439434568600665160373286404586602171817874129395269413386932225236180442181156599500112046797141155950236893387698038067444633360128985684119088558520044249070898925471612903451103199594489583629601559997933711220942976287115520767651468307541605250165435913418896172668259396065462428200452231896884568619378200335458650802886833641846571912415212312469476942036954765405530098579316028668427781156421036841975819613122691012895992924405437605175119873654947982054755774134479670043191063367994217670015750377274867219018025815473376290444246977987579082537129726296740451336646074647833471148618084654723588964859444674431230439758500560987335882386774620677015648506233872125235011275580690935734351005078157703432110959671114854906793415645074810966969655427496928903094369694923196995899874960641762115918229292528413523968694028420243380764708388674345159399464)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393922202045690913353036244712880772264754]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 307 s17 12800 (Replay.Compact.unpack 307 12800 96496200490192025350892545746775415896011576863961028213701431442314483603730343032595454167919354585635790153230559278781513523217050583227179563407061991400521940055427981790421177844036309451564943763666950271674174185794768118932001529972327674312186445464020926290148369792228645519691904186776877551098666288513762983523633842751404896492282834781244374348288157485426144769265123665015417446453121002727046166748162147708516221821477753402292187989283446430852416871512310694579630792391512639733930291057313714058347710839803930113102923844852772487719667286401700925473039248496346369539905085830061725059621967407156197582170344469088391851574542149520111262690850336470348986681202455015379297137564336898065937683320721796585983683893943044332993634902639674484971863062668643851023956201224414568249764000272396406621974741746306502619196265671207058966391390380718806970912221997420030479293529297346664092370412787618893919638876071172143723754802999878139513477788978282489703199214102103742580977737278432196501743667791729883210631907547175905403389933209539157822988517950629603504187264809640704323451420536110575829830237196579815121713733417007887672173626117895111328859598817500014384592759945273057296142517913857461697748084640110295219461653283732649306223555621142589413984667760981145355160625687883771296823855204543098803828319581564013327225968584798545668093209364206920426351547031176479100637483838438337195027551352769190458785198639911960759509231234568529163213669433957065701776427016551506103855913879818296691383853525499008298468407272615382020089813173711103385909427815886864720591451806625456407924335518995611959596)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195424465962778880693807928769254415122382149213339602877677568 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13106
  rw [show get s18 13106 = 115792089237316195424465962778880693807928769254415122382149213339602877677568 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have bit8 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195424465962778880693807928769254415122382149213339602877677568 : Nat).testBit i → i=41 ∨ i=45 ∨ i=53 ∨ i=58 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195424465962778880693807928769254415122382149213339602877677568 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195424465962778880693807928769254415122382149213339602877677568 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195424465962778880693807928769254415122382149213339602877677568 : Nat).testBit i.val → i.val=41 ∨ i.val=45 ∨ i.val=53 ∨ i.val=58 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
