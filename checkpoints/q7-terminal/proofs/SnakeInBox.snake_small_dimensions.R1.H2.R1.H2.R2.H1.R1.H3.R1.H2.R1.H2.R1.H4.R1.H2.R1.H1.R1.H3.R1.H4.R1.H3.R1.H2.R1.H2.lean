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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 77524764762243))) (.fork (.fork (leaf 90718904295555) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108312969388163)))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 41232558546947) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (.fork (leaf 28038955950083) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715)))) (.fork (.fork (leaf 46730922074131) (.fork (leaf 46732801122323) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 1237015) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768329) (leaf 18143619751945))) (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 101715094462613)))) (.fork (.fork (.fork (leaf 101715631349911) (leaf 101715094462601)) (.fork (leaf 119309428007063) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))) (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 102815008776339) (leaf 120409073901723))) (.fork (.fork (leaf 8043492070650799079562) (leaf 1302559)) (.fork (leaf 86441664369572614550798358) (leaf 122606218076311)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 123705863954585)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 7084274890716363292816))) (.fork (.fork (leaf 21442960056323) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))) (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627)))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 29140078338053))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 125905424130211))) (.fork (.fork (leaf 125906229436579) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 57727649128487) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716705222823) (.fork (leaf 128105521160359) (leaf 101716705222793))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 102815948431523))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))))) (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915728511147)) (.fork (leaf 103915460059301) (leaf 103915460059277)))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 1433647)) (.fork (leaf 61026049810471) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 97318524510375) (leaf 131403519221931)) (.fork (leaf 96218744414351) (leaf 131403384971431))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416622121) (leaf 26941189333009))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 132503030833321) (leaf 132503030800529)))) (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447589) (leaf 103916265447573))))) (.fork (.fork (.fork (leaf 134702859493557) (.fork (leaf 103915996881045) (leaf 9002839869819446395028))) (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 101717107859607)))) (.fork (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 31339772813353))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524279136309) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913)))) (.fork (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280857)) (.fork (leaf 9150449853405299277976) (leaf 103916399583387)))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 139100906021037))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298023808193998979228) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 34638307647519) (leaf 69823216607263))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935))))) (.fork (.fork (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 35738356162593)))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788))))) (.fork (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 6912811079))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701))) (.fork (.fork (leaf 57730333745223) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 51132727140427)) (.fork (leaf 59929625469003) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 1712209) (leaf 101553310987325458780586000)) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8855378520966094717072))))) (.fork (.fork (.fork (leaf 1728595) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491)))) (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510599237843) (.fork (leaf 121510599237829) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784))) (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 122610379350219)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725718556749))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (leaf 139103322218715)))) (.fork (.fork (leaf 139103053766869) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 123710025212065) (leaf 9445746397716005191888))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))) (.fork (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076773038304034852) (leaf 125909316706469))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132933) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 57731273498665)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (leaf 66528037642281))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 132506789159081) (leaf 9150666052579048063144))))) (.fork (.fork (.fork (leaf 8855486620552901755048) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 131407546245323) (leaf 130307900137643)))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 68726792478765))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735787) (leaf 132507192090799))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 1974385))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192107185) (leaf 132507057856721))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))) (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943288))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 136905641238713) (leaf 136905641107641)))) (.fork (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 140204713140467)) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852675792886373586534460) (leaf 139105067180221))) (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140203773386943)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))))) (.fork (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (leaf 70926889394241))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3178765) (leaf 3358995))) (.fork (.fork (leaf 3178773) (leaf 3490073)) (.fork (leaf 3359007) (leaf 3457315)))) (.fork (.fork (.fork (leaf 3211559) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3359023))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3359031) (leaf 3375425)))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3178821)) (.fork (leaf 3342661) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3391829))) (.fork (.fork (leaf 3490133) (leaf 3490135)) (.fork (leaf 3178841) (leaf 3178845))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3211631))) (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3359091))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3391869) (leaf 3416479))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (.fork (leaf 10201653272) (leaf 10469212167))) (.fork (.fork (leaf 10470088732) (leaf 11678048302)) (.fork (leaf 15033491552) (leaf 15301927012))))) (.fork (.fork (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16644104312))) (.fork (.fork (leaf 17046757502) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 15033524320)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 17046790270) (leaf 85771570872336))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 85772107743256) (leaf 98966247473176)) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 86871887822876) (leaf 95667980976156)) (.fork (leaf 98966515908636) (leaf 10469629980))))) (.fork (.fork (.fork (leaf 13892812828) (.fork (leaf 116558702215196) (leaf 123155772080156))) (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 136349911810076) (leaf 138548935098396)))) (.fork (.fork (.fork (leaf 139648446742556) (leaf 95668115193886)) (.fork (leaf 123155906297886) (leaf 131951999451166))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 116559910174766))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 123157382692916)))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 138550545711156)) (.fork (leaf 16107044943) (leaf 16107823216))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 138552693194836) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 0, 24] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 15, 3] (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 57] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)),⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 51, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 27] (by decide)),(m.upC 59 1 [57, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 53, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 8 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 1 (by decide)),⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,46182978195467,81369497767948,310099059052557,362875617185806,362876690927631,362878838411280,433251877556241,50583172648979,59379265671188,112155823804437,332092513292310,340888606314519,340889143185432,464034445496345,393666775060506,464035519238171,85771840229404,94568470122525,367281180872734,376077273894943,376077810765856,499223113076769,499224186818594,27651248163,57720213541,62015180838,53959954471,62015639592,62013018153,178140481753131,230921334984748,459649822396461,477242008440878,512426380529711,477244156055600,512428528144433,459649820430386,512430675628083,477242006474804,512426378563637,398961164933269543421546551,58794086456,63089053753,55033827386,63089512507,63086891068,34536232497912903700542,204530908565567,239718501879872,459650896138305,486040249208898,521224621297731,486039175204932,521223547293765,450852653797446,521227842523207,486039173369928,521223545458761,21745864779,25503961165,29798928463,32174977212080062009424,208931102888017,195736424386642,490440443531347,477245765029972,490439906529365,472846644777046,490439904563287,543216462696536,208932176760921,490441517404250,486042931925083,490440980271196,490440978436189,481642737930334,34536448719079703908447,244119770468448,230925091967073,244119231500386,525629111111779,543221297156196,512434432610405,525628574109798,543222907768935,525628572143720,244120844341353,525630184984682,521231599505515,525629647851628,525629646016621,516831405510766,31947657327,33021399152,31409672305,33021464691,31947067508,31946543221,31945494646,33020809335,33020285048,33019236473,26577834106,26576785531,22281818236,3664450022650534889795930886269,66311590014,67385331839,65774129280,65773604993,65772556418,67385397379,66311000196,66310475909,66309427334,67384742023,67384217736,60941766793,302267762492004626020765834,274910391472267,266113224183948,266113223659661,266113222611086,274909317206159,274909316681872,274909315633297,257312834621586,257308539654291,556419732115604,547622564827285,547622564302998,547622563254423,556418657849496,556418657325209,538822176313498,538822175264923,538817880297628,279308438048925,266113761120414,266113760596127,266113759547552,279307900129441,560817778692258,547623101239460,547623100190885,560817241297062,560817240772775,560817239724200,543220758712489,543216463745194,279309511921835,274910928015532,274910927491245,279308974526638,279308974002351,560818852565168,556420268134577,556420267086002,560818315169971,560818314645684,560818313597109,552017925607606,552013630640311,30507002302834934255472677865918650,18986355933254229854498149997875389,3723878398533908715133967536319,35421856170492501987521,35421892403824187412676,295012731564574974149791942,3367337155829698736959615799495,311907879299243541086212297,23909610725211147210954,10469216459,36780085453,40538181839,44833149137,3490025683,37853958357,38390829271,41612054745,45907022043,120960507810012,116561923903709,116561923379422,402469848453343,411265941475552,398071264547041,398071264022754,411266478346467,402469311058148,402469310533861,411265404080358,411265403556071,391704363136410020340699368,391706724319651455163306217,31289353326164871090410,33650536567599693697259,33650680691583862575340,394124871286943072905269485,33945864629959086248174,191337842970863,200133935993072,472847183614193,481643276636402,468448598135027,481643813507316,472846644646133,481642737668342,226526510551287,235322603573496,222127925072121,508035851194618,516831944216827,503637265715452,516832481087741,508035312226558,516831405248767,25962752079892577304348280902127873,101210296579,37635807919851809476871,93181881081063554290827707446968378520659747344650,305892768649057683332469004,2079965361398734984301899256078,111947714831,110876397842,139587144321126226558567657786004550357399794487572,3733767402735228284338795843861,114094936342,461828554846805744978694424,473913975381508598435877145,2476177510334555939557612818714,494455678061052546466844956,2535607095586705494856107430173,295012731600610359648588063,2060145022143449308805405741344,2476152119350389026210031046946,113021456675,82956423460,116243075365,301056917940763964056211751,291385511383846930658562346,36750364204313750999340,20771653705709708026163038458679597,228513546299462681098326319,3268312835528038054057002471729,291386101679666085457367347,2416744297419774144188359414068,20203726420095426365493659035701559,102286266680,113023684921,110874038586,297423793991242605182685500,308311653576219430940381502,28042366043830084112704,102284431684,3773395991840173693419877044549,696981374102783336584288512231770890441030,110337495367,478750269027835068952154440,3070237586602510439716137668937,295004909280271238586569037,308304126367774272855937359,2525627403204806843238224007504,2535609513438380717716632736081,37783417958417406103891,309521760131528172886528340,3783299521305122794240196153685,170161387127468202615645079795671437659,470287788290532664729211229,20771653705709708188292620749050209,470277161668759962972721506,67797605706495997883648211980384342374,309522645683378482124132711,309522645683402684265075048,24015571433298488652639064568369514,27009186215327559356779,3723877189608053071708579172717,170161387157184808187556202357419348341,461828407236833154376339830,3763492480381354750471275680119,309522645521242297663721852,111948763517,301056475002715806500065664,309522645683343297752043905,309522645665370692764242308,10304702166201142054406405964435848,20771653702081897369456455469699471,37783526058004213338513,111950074258,102284038547,309522645737421677652578708,3525797111177821447951515521429,37634727005355653271958,290165220424088119545827735,295012731672674566863458712,3723878399419406515654096589209,3179178735880328632802003259804,2357267556681259363553881133469,2535609513290608606741472973219,302259054529800367040696740,2535609513438380752900200042918,20771713129248264249400481673580969,297430878405763610013012394,3050428136091370625695795515819,2535592586705838537843216519596,2535609513438380695726400180654,2535609513438380695724521132463,2436495720376259463441191571888,36749283289814641971636,309522645611292299977789878,37634654943360616010169,114094805434,101209903547,2535609513438380711117683921340,309521760131528172617109950,302266581756288516842918337,37192960000856571285956,37488324078818037895625,309522645611314291016176074,37193104116044647141839,36602664210315653419474,29856974740725743986936139547644371,29856974740725743986936144111047124,3723878398533908730519077163478,356638134624984820550341080,70456386216624323759461067773664432604,309521760131547963826409949,372358007887384040822149599,388074043542374220093329888,43204940494870398008804077117526118881,2535602259293131199580342620642,115170382307,461828554846790351815905765,30506011840789780536677421177147879,3733781910583041524623105069545,297423793991242607867564523,101210690028,479958604479581744309408239,400169500385016218778800624,70457359891139638563532955323616924147,110873776628,3060266366442401038075685769717,115168023030,571733533401487125740041675792066562626043,3733781910583005487027845075452,3050424501049680358194627777022,1938453072505124126963317885607733932200447]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 34715543948705697495451314380104937961668203506589166483074392544002139780207769219119217131645104980565740652888838373167627655428085709886397538499562576745390901758670079106793874009817941541228770916301042701031155399475394913924811174263664982541945355114581957691165927222041673848577168879725716406825507697780452279896422480013598286958682246549241226048645825247086145608786375857885857507551192715947612269810456106815428203523048280772693531851380695380089836967045098395072338646833923614247081997652945806052680380798758400144248615458348553438706391897292062222300834265901507471700660222170475764907948889239116881767887096107296032221249941294352218892638690305229861411157090535953867025021410692833999573130730328646844323629950718419967144386473351330317489170944183568761930628777619899523287196953182523911663141180502425985412007456959517439467954863836453113395562766408033552975016448822887377980283724711968600739908561081189615562641248064411878563516897552455642182864164299948520269768988025184856587955111716297072961673371779751097461638218423807733673253669919499567415370663570293592102932910961165369872487901256298996091326534777008306842377452864547172173763504606697762367582277201140816852839580633311353704048862591611691228000506030024809114669710556614720467593318609355708155884759265342878860114955396409421821960859552627184989876522250313129565477943085597795813933181466256678157643349574094242718269395818559743586828949317495978278196494217171130819688741106828576135080794228121005887702028076621532378491800301085171491700592264780596719032369762552595105676766766128252680988744584350367793194222844955422137022577632517748829867589167151809006345322653046935779344305243571413690699445150130523026697117707373920374704037053224335819611139700286075542697767286174092542159571162746391151994642121200816208420963263709424773723327916903854712052578521550691868997671355865298047730284944894940749834845844982247042129834625828842543674128510112344064669764541391182235155916360331965318015028160343954299649330674487045161280567496916712771923416758789004386430109507857327351803364716202325501175852282763494742691287358206277551295867913106401854906599904228847369012647954032604561006515011484312668355326154068457067909168249639659216570654441517508302940876338512785386397696268491265500533190001140888283299850737683444829767283097278192516937995384351093306521724350694574252979128134466306180273760567600080561392899479973670808193653187320455124371008014666762158835868746467576312473667941377842018956926449828928349903031247614645337797657340681100502656424301534098878306572098501449494336717875106318113729599607208976667379575975534155752948209069048486401732783996517350398500293099702999239377947418689276698752224787725693643004631045558002332006120382877287296780255145968043278947072937948452551444623631813695608549943814824038627352069351926290156077503498277412355936799277060025042409755694926436395192318348029094203497692922303539428461574726204319141824748845830162013628428643083839068478116143398336252206094033527405180978604670345904937844505176888740231781271269443813018809945256173928138880982971087762667508892534183535166338869637185015186900154398605897056756791208512125370404223717249001863106621889711052043241251116884771873203731975020952697330564133279262494009263005828318260147164068966023285684904452611348262454060768174556842538229782903123447057128778678822258273735857267927162753992915649074745429429880042827346342076467912801150295954340150048663835039252109628042389622860149771373256165688657099564829449476160729624433376104312437181921567522948421499165226793034336179716625408408264048180803684311697393467783293163970965147223567950404699224014976934880562344969039223855915433059931059595455544443055950937497525163550903238527163805736171768746148201274699543810759837842195055919032180002836003233677607764944620886223071922847738273172688411645886350595064109941367391220716379461922523648691633781024836576591030964665065877324408854976797351763546996826016170002410931336789590068128262330987437614718641099281464934119612095574707288938954911101736113621251778788039234987125209609369572949133976297802965567306091555635695959144480384074238233701440310771685267371464715912872962)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [10304662541229516724192954207572490,114097164815,2535602259293131190784249074199,1257898213499594034883698889242,303466651661380148934578715,3723877189608053071699988222492,3723878398533908723922275439134,3723878398533908688737902826016,25151356598886822673028008880935457,3763492480676610742045980365346,2436495720376259463445486866979,115169989156,28883270503974387380156560709915174,102821302823,696982703330828645146361929322973008728619,25962752096817538850997489246409270,111947452983,298640689452888005488022072,113021063737,3763492480381408776077034000954,36749337333016075899453,257527470516024240295744062,2476177510334501825987165655615,309522350517430315079471680,110873252417,24015403004543193405159708329284162,461828554846790343225610819,2416716485041508486718147039812,372366714822651027402134086,2505862680440541867432095126088,163514598081719703039442565708676731467,305893801864919384413311565,2505873560773080431897114186320,34831632655246777520722,3050424501049698372594478256724,111949288021,285340734711801393967174231,3723878399124258614864468775519,32470161148251430589025,454574999821002989960434275,29856974723800339718409370964759140,37192743583977506771560,299836625972093283296219753,85080896283817780883480220993607144042,114096771705,297423793991242611088888452,302267467254038449236808326,188614860271684261275112071,29856974733472189105270564448539272,33649779844097590301322,85080409535713575534610490663407587980,35420667275173707649678,36601258895891119215248,20284846164662158320711406885868179,23909718829193849737877,33059484033738884518554,4540129834176254620,32321614270791040504478,20609295381579976222024048692826785,270822406301289403860783778,304672329250560597161808547,3763492480676610709047746138788,32026394321216353145510,37486702611429177889448,470287197922664710911759018,459410703171527897864082092,680637185043761743939122031412482794525357,30506011840789780536690616122512046,304684728561435151883965103,3773396000105323967916474634928,85080734133502650030519274997690798769,5709671416650001142840272022768066078206071474,25962752094399687247816819125555892,2466254643221347166923028042421,2515763782460643874219018293943,2377097571032919136386000229048,2377133843235266624492458087097,301058983453555100071367355,308312538371242875119604412,278084522940441686430323389,2218658173032152608243228480190,2387030109256473946003744887487,2466258271770738283597288837824,2515764992124405432535915303617,170161387157173928150219427905388024514,165508926833421732786123944869269213891,1393962083348219515827363953210204632257220,170161387157173929478096770836324029125,170161387127454899856350289872584315590,2387030107042054009225672004297,2466254643222373994235138282187,3644650234838908650420291539661,85080409446555291025279223808734008014,10385831803405642649075439992345304,30108185147923100734169,32173968282603196322522,33945143970446965805787,34535439789602838221532,31583672463447323906781,442485446296811935570006750,442483380261475680100225759,324003335781555780356018912,355439244482743809409618657,423138205676134613663027938,272040779628476411782599395,253902021312832249476518628,2317670402008572980256427610853,406213243949297436000260838,454574999821002981101966055,308303240906033340366492392,279289906697023172663087849,297423793973223807016080107,3723878398533908715125376586476,2476177509596668168808595821294,35049271596843900279592537636475631,252583825181264243213455123227094586096,493256788495342665231176433,493257378863210619048628978,4090253029095270880087980479220,4090301396164705704361229619958,4209114615680069486109910995704,4248752881947676631531862561530,475112864947218479671546621,475123491568991181428036351,484794898125908214825685761,489630601404366731524510467,282920816586768161509872388,282920816586768159362388741,282920816586768155604292358,282920816586783554941096711,282920816586768157751776008,282920816586768158288646921,282920816586801147127141130,2377127796244516895956285657868,34536232493501968683789,30255578934535570723598,34682797512225863111439,309522645737428285192540945,36602663928806581244690,20284796639806441709928708836299542,454574852247070182097589016,1198451700629332496592531133212,2416677798529620899475105157918,295012731564541987458781983,272040779628483008852366112,1723408403692193909041206792996,166173459780896683451945461498086232870,291385954105665107338072871,278084522940465881591714600,285340734711818994744169258,3819512132756706092,2525695107773648276458404778801,34240472021809630516020,2387034944959824477513550009142,2317670402008627025684533744439,26043881732822558899625518589285176,20447046011897116604632826269274938,308312981777792936201655099,162185370066125326029101556459362980671,2387034944959824462117971301185,167502525477800362327216208234809529156,302267467019816075650634566,27156778182317086839624,1881891329073773311748234580810,155536227646769579642156153874609476427,188613679680063543058404172,308313128739110827594748750,93181881081063554290827707442245111251893658456912,2436525944407211570107343934289,295012731564508993519981394,2466254644403037672546587513686,411048357058066173695497049,696981374102783355927101626065837685740378,309522645611320888086336351,277153449070441320806481346283101098850,299834856075418936533095267,250568889154743003348405205077494207332,696978715322273223973710376501422668944232,3070237585569438710798272664426,28883389355890008650011861386040172,443691420259010822885675885,102285611886,24015403004543045831202720606360432,277153449228916991009379161167478526835,2535592584787088904005767172980,24989077562165678022353925388538743,4159633292952730481638818845560,2436545287220307378776486646649,279289906678997778231399291,2218658173474874466012257719164,163513705180270131314024230653755331453,3921925832277013384419533460351,32173968282603196486528,34535493832798366831489,36306615475246240863107,363895527150081636599206788,3060328028448395935792596390790,170160738060650326442079294629293331335,37783526057994817868680,2292346735076584550212145894468149568476042,26043881727984345999176293940335502,2535588952401153197015162557327,7553024106797208068991250214271067637046718848810766963602,2268127411667122595333709861779,2832520458062155433599218324373,26043881727981984815934859117728678,183443280986085054783424260130090390439,22392978635996709780170508754621352,83086567542033778560863185592665510829,10304662541231287863867394925826994,309522645611320897482625972,2307797108824511213115429229501,18662045389796670932001409809126334,18662045389798590186025207089468351,295011108088942715088802752,85080896432399607344587011642351162306,2218658173031143797527308800963,1393956766192847460915329800310937283859396,4549820300882864026717566634855085872714486725,2831163636525122303552369261923577744428555692203681583048414979829871676884194257,2238421686427551918456736682962,295012731672674566862410707,5397335738024849505672120249802769003003909079,32911838036754411623384,10385831803405641748329126239179738,295010370201160965587342299,265995560126495510560412636,2297893588806168727225953850333,309522645467177112707240926,1388516896887678726222996641882120607732706,1350403942564537833399225782042702287705059,593522905270057345984512122461195089155049,164178806342230369147424784305559049195,2159163297520647770226830480365,1361255759516408360197053730528824851633135,144902403591351316127886677234905125872,24096770406033785638477357816878069,36455018197933184127991,696978714185903634628921937929201616294904,298634195532309352269353978,25962752096817538851017280992875516,277154422952952319775224271699652514814,2436525944407193544710496949247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 162331872149297887454732442760694871878071246487073645337216568118733949324457946803532510595459121956482069463025549608328375336146077752648787346528224507075434481611148013434950853218790648033802708742214433953486848136493479260431788604825036515340802768644723897190467512026929909336309942112005348283918864055516662828859944522130162885510573731834330743678052398992226242713468337750376421509134932693539576278895445363485063936080390731768396351339483233765794232505674606075037072436454439407257585731597939835178220643799392559806513299913716807732791932551430559663809590989303415195167794760938108657032654276087281147172638038195528718533424589751408568584329436923501446297972717645093611226762195268746410604401468677069908472512510196994965166299325948352808492581540577006506243354780403627360192924604735028934645999692901907302592567552802824396485321021993790238276412084566944552634657645844238499242029879922364618593577611310415461559988215888788185450045651914059168289450097294768526446905749504292889251899460467316969338286335434308887794517940579622646264549456864998703966002214788979112781450610913778551882166796514453040010722153028543717047204848439736359670580443224840748260930839905276443508228209162857764183436702887622369563967606314586900788873937690773540312727543951483371498551519996182720334023157471411509223213502814200729552946761428964291325083991290211749637117750650796218500085065840250137612006393969281037225473254326721075454866477473771306445346648549588133180208718563949705170199967035129193406221547519179413443049982535052726464558702756840257859685722296114276122086932620302678682485081353690360336455697414785328250418991895756693598813645198508619576107616081799092190033673242475494413026169213921119640714737523597405019196474587898306561355665547348729861931965992886603168567519534634468788582008843786828238928257236039583385081926965797601149830605310626703349982766945510660721186752223130620509234492079420610032888295859423824773577927163228213835356795493727200310775011997138629747701184766614841019560880729186910599722521993747313772176330096821911086248191986050381579934396888471861480920685953556781997327926279906501607848700643569724456939157629461907651485349979192746943689170257919736332293812447803011833169416759887069008881282817263905668547339052947472004620989492519640448042492315578413142727794716085520489216591804515222514122592768758642167948287187035878245044994453248150540845123896950617846661667295976899344138975770338204472985878628953883396609106911373627052134255790337195094047288852566263063316308329511798089826820989889726919969731337014244013831391291672539129952373873504497741281577878554741188091381535821293271628829509593828143523807961375162657497976646648571995630886076058181103621916767741523308109558155696626276519755474097179839970588194999055772657443654677152712270600937070519189683254962913124421223919477468834409883834189560018313799814760648200659450962364654926528356379737308443286725750843456479348492855874285432491071290530639276186592198084308165134333937740355402859722092091735008076885740334971025824940223701309469947816267474902914916994072533186254267614092885818135794421497257945813940301417815484902468274690135624308267934150995829513628043643054469129176263662974586224738232986602143541624553788150217585037377827723194973960031490050146752227883232840573810641748786644222752752424812770557108367572935512550005840877988772177166806491639996355048601474691775253693332124608899369246859542590468560416761295093300096649962551594846685019987867701514931333043533024264440822393893995605947008421261704620525010959578666667215696785847841374478872123993353382863063924716037347387956769862827653452421713362258450158878411935649643311063415808981737377273975211772892391898995845324691011968882675639928582372789795062635798782649976554305154744941023222)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [297428959638095568348845058,2357267556533577324573147829272,309522645611320887280112665,691536856150918650112532729344155108447259,25714123101295973877070237177899863084182332897270429345059890,85080409585228759254296400410623382582,34978918342278345528377,309522645467163914541175867,10527198652596599713235415390472201395166385214,3060342529211758617482721498177,1361289658887129437629985866436475190383726,309522645467177111901934703,1285060426603059688532028570113119282402416,33208084954392925541492,34535439789602837730425,1393965405119976311994013767152588662117498,19959772940112653781115855713047675,285340734711810198651147388,85080734113695610434880810926969328767,259947093583189105867265153,2436561009897618968197820126339,276876482852898333780481156,42187625898326715601497396024038274244984581974650645068136770827124085901,24015403004543931401038843736167566,309518217906306064357266576,29856974740725743986936139279144081,1238086335986491268133580739732,309522350427382521721099415,309522645377118313494844568,1361292982525234388692270779564035243087003,3451289536070214346485341732572229238769459833541645320290524872971438,93547390322096707022329655728941594799471171703988,1393962083753946968706122509025764141044924,36602375944750834128062,170161387157184803759436836566828192964,4143813095423579333,273244834714925284021343430,3050424501049698372593137063112,766338759883163534791085469258543203280435117420319952,309522645611314290210870481,2218658173032098565047700034770,3050424501049698372587767829717,85080734004727866412416634278225384668,24989077562165678022353925388408029,3423140386208716014,309521759915285021760066800,11107099728096437515151767071385572404055905523,2278081712620871291992487630068,2466267943767591010989392139510,10304662541230549831941871387677946,1393949454384046702454935504988622505776379,222466703393909317098968317,74445774203715787254945616538280203518,5709671416650001251754816520731342320740635904,2535609513438380730910772794625,35273309543754053522693,3763492480676610709049088316678,3723877189608053051911195858196,20771653705709708188323414859715862,2227012519653604516969650643044061765899543,25713853331192754543185989941657588863560469056541084499514665,1393966071681293525720833334932268313875758,309521760167585557207356719,36602664199287515419953,2357317124706043034587751716146,275658110444597381373498675,270822407868612443466765620,2386991415807583766335438624054,80427462424200768616662332784906343736,295010812923025336249750841,549939509884731427354822205739844720661820,11419337388782050767715219120667027886721340735,696981374102832885625458337764288428250432,37634781048553328579905,1604558906218305766707298178371,308303093296051953671116100,23909790886787887797573,170156356436161060409876254653904983372,93547389995386418495138174846317768254511221970326,44214974365898902536844484252674918008472383722909,696978714185903634628921937937998514689439,51428221532992006053988791279798733313691399298840049721677295,162184964378319172181372838478873499127,2535609513438380704522493203960,916163881412275049844871499396463470520455435712994804516217547986885269721682115690097278739436959634943]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 114736045024788874097846657423394420513464082598210302016347877916436955577346008968115015891096067835713815703701187550961701775078086556580858184628804627585402844142478083874247154256315626606113602934249137377344594959155879296766109405331227877321439828634708824834649152628794369591713054363184976277048695119037287410721710341677485739384376245517558079795477117706925586114389430610982223660878519047170214085964313820882896154056372412780032580730998969402040756234084038677769300235133166483456385991109261885031420317469033147712513150502982329907687893570057400693207274900749381119402136169150501242104976882003843613018667708817418609702033510456434984193931137593962705616296678755267519818645006643082288859666882206280975526769025946288649312155869481853523787292801914021321865049782294952453902389128720251225766004434224281637805002661722435639825110881283337866785890638648139186268529303207368235171319170809064089286715361096246894597134448547741384252999551215300807630313901763585812723711977861633606241139789001975637725327466425251574373428859273865038962187746605571504077992901331562759561212286559816222195805499434333319881640501409330080789276484403734020069731475820981269828136805695003343492797158051363007924254603400041383397647359661998115694998727494929686888101198317647759538968029581302789004982159863661465380934036376592742397505284652506369388656226788287657883655986145141523502911949919475699117620369112119929545067679739437894902082338561296133008665096169890674531342365284627343230851920518683341092694710181459942296096764359518885075162250600724804930427998717590848705360034871212865079015468951011603889450097927442727315651934096660756738084824331833990807498940591402827993012097516223525990769569027616796102366807427162674294593045797497666196974710941118211655873206299586157182133851652580429383868956345819766524377491389340673195324428345346133120640933429012114545696064456674502219369479722474309400320254715985315867353964103635883004264714056447815926174241599517280934731417153394338311174977817572065458195815897480902389942390796876231433742217350139960840937850175477617777107016291657809092996352004019259264986593871622859258915394553939945862546861980148484763118857569747077760798947204151551431771333785069525986979322727319797236330744794068488377730129168460202827863363283442119219771010741084078581412678947219382260517735240887588787309602990241716184378827371749057252515383316793768249088635904848002396170818038720884195137126103093764283193983187396667037119727728208160957151208817234938932902958508516607666051611311304546907179908150232287371477139788284216003907528641556797373742096926836642927826759868988936835155846789364126372556388836981480756742662068479219364155463004518596145066965435419726905486574446464007755478761248779415230271618972031449546404596203905829313213851838546687792773466497916315142155550439505190084639267868043905654248716262020916293913498059116987444362037868722270655083820579015119178055567053325882656372666016448842142314400397483990073115457791515659568196993897271252680599956666521004659301240035704832698)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [42187625997047748386792712247613078403943112760223003508726775935498655247,305892768721132856131065361,6277859073851563239012302649090201542313115963874981320211,2387032521352242679496432883221,1393956766030370299385647292303201979471382,117296791689105269351296824068380659977167641122352,3410836440582272025978909450179294715076718369286823433708632057714251,2416735833167915194939288622674,231612230582585987180311504525220320055754123814761149860255404556182623229831,1208809258162034560131128187330554728585099,421299991533958167870143579925578222587894685336055606948639053719,28272963835053550191922205069289465785966844553628689676026512494946031571,7871654445851759026022897104764745361519351805106375759838,573443833478797103397078159309241663258618493587372718287251569420975123113826468256365417577932596844543]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 35885482098262272163072807221489813947850010706620777195357324107373836773284472610973954591060697009869729221153628715324096451735258157135295351875374903336282265063031792438825451913712798452969830389500966376682922437370750185690494718949562327552541459304574718730152626473069857956066981089751628595010242881166170026621291942353611121106947723170544093745893233202493285521737375376566551504351874885429744296725676561515897190835607339056720114913344239511443049505303986777898788170236280964231285785587122077551969939631626161116641022588650673768350179852020737941278270365974396110221951946553905764278493532021807981365327301319690741572080702913188970645688777891253043408435633801660632406176165021704407616669791530589010003558756808033629429137174492566405258594840581259861743933038273193471847528374554691996947338971591083392258141306303780787087336759315892945747570665323477713163637193567922140980400293301435605355483455446565207307025731209997792273683544622689601409324577217952792625876265000755654455847531045512974916339903730013071324141099465322763571524275669430769429136622873957383503699130790777203223416733250722476005655217059164868844359068885288034209135428147194101486902656438003797519629382424667819659679085278814563795608099797713867746427298974798181801789745989197323395541642985987123048253659106886122770490811654112675428600181808372151899279883947822158663469362845241262600307514107009551640260296489529780290250675339547955377901637052282922656782068245556844849035701872301448661556033970172718408545813302675381962906702766768530080275303471665078592204266448370278098837925928157057483808513307841927854177467697090894671350602932188345671284967085349490380375503873268485080394602235361967351279644219677420081120585188327168527478889757144018909480973900950241053647075226360060340712107906312231877056728746001305117788859246441928243815511578438650149839764127689297136565312539133962219804446695782952753256416860162934431199643587567052503794732801231228380091389418112008012373610657595813298038233103780825059550469909431853015665924773359820450690198149952093777172861526711519838230939818462031244124318774527823465550220321681759717452151272165050924587974514431883187015509906470254943649041564681384678281665054777757091259250480109821183407505190815268189663267871255611387334918957716304022342990744791696099057622852619060537097044046463721367719481285290308210302253737405035385453742721224616052657198348173414260542369779738421382978225317261839909492050736511234938899229200693095733770123503547564057729242494839151476554414137690211722087229533809584545216938592001646388687281181771137759730059256974470141623817309178508727243550764046690373380865542293692445833914565110840883333884425479778749381)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20528274686733089239515555171277100,766340218976020903199743975719018742922106442494122297,2535609513438380717724418382174,14318385205435805923904640073807988734066301292,628644615024774798034516373711024846781207508401625700175086229890,1393964741316947935520288144322915436730764,2535609513881012525482542340498,6277859089197464246349670862464479477239626397088201185773,6277820178543024317596032247459059789591967907162058791410,127330109533027051438468592947707628953317666349126202305111971258954442905376182519077375]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 433266623098946930524783501254844280156723257281985423844708373634660331199389592277649088187614854031636784403158409706541299620615466622740595368126964649746520323632139094360202491914230115985191278666128765348827060050547395773704160588966938529262674098018101284056647023293146225138088918411181296566984859728155451775988388535467746149357537978336244486170413524174469370013550290367446245058419657081141531833515239086415267748461553721662327883413902125147312993753726555824573874751019772331368499137137900335340411253460985348910264374417598628382796057253281413762593739116975212952299585444037779103060841992706829608577990605211658652334802674330099220476454282012178156868663025895119106381466457111901063529248347419474733133951365843777413929552097928085415028217987884818253858405053975880748962698303758325676590965973065529594414948122347245232711414357907402858537199215052467649528432148743443465212662231868094366860348995972341633176076797115714027006624552871846019399611686667447809478802833984517805382547059718632507139942980477031486292463502705568134993667489409837151940952623996558572120127897610204193901191277772815701727385197637573236412587241366355355083874491225308262820500377179006853562555486764948029965390459825643019421996254469735811872865098520515773856776485520148197290682931353853854392714040078422630919497330544697489212063424046863295316649901972245932303998795913529211123119340887365966833879094467063615762075456324353160915235553414675375810766489479930742295674403476072142850349157390009687333024953826947949773518838910544284437010211680650955265378936790095906809239968415342465196647158954447247938183275238956212573877225376926269805192586046838705292182749917793715707049968786617735973435059293293183967856274027855878941280227967244352708679555856486067866855506798674159027148585063730300547054860099207895709566703630716004248938800743526173490039642081407248443299408232682826066478241401265302898436214776516071051058026904996408353260880724702268728283097555901528367405522500609739543741167002198707113081073001969737258250642199022465003385671809511594583637152868872393081586382051702517811193616502163881296746114335604488918825494136002883146202588541045304972628556553869025762102702867553037820077210624352418971812753603615962102071249539540112696053515674468194716105241568019649320129505777731386074560392540329228689662050892924483733012611844163038980679193731972940661542288998094974035133706249548908163851684046149771249510185031571097917858939424200094315106390576501744597155855148050960550461639709408702599267958366419034954883879380573910963814130322335215827052501580153908471350773297515059299450950373809739987601678557147061718948637479167414352420280688226296892013773956389445554091018629688621597729770057702263227792)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3451278015931178885373532334022766764035301851194674176746276103527107,2535607094700991517154474826436,93547390011721301660124997036013030141858696534814,1747775317402065271117677949745274446715693,6277859085543710153022413566767066651290090194755965033410,90989137948768508230339934567688428664410050796496,213350505272765358907098607389644561361,15543241093599986730332260819276581885016812124808160367688719776426147289043273915391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 850597190658673390220512795328166572370901661889285267457525401322510065613556632936379283299646620852693271601513738108628815537297142513067670480162165053680169752020561678767477713189080699310598809921530169863862765831910435092309884231122960148319057296953285295677824932015235829657077627843256532191973176681433360129214182888703777546667467832230672149465353741302798545954100494548970837703499668274035248524901392182970447673559816586471620580234162852374472806278559555109634042860114446267084670075583659181376614829656337853144849461602710408121007126731939430907405861719759609501702142537912921485532326557556241613011352197034631280417910886470524921380308682541637146455555825033638655440884005674698383322714476507434021184060305990746578128360719243168021497940220445964328283351491988535408441195580895225391680489676489971509261891163151296847936834898315845480418393816265931986832596315181778425557893706671322406442071063528637274316056028787101537559262405562524823252874511463799525407217175952931445876706749887232866536354643333435330902991309902923077107490146857899769119381081074887312061924135640206051019249772331126623550134362978988882224266065437289263888604922120390132460698570685591374058955856497676501319152193435568857587539914753702392869160397885505258726847324347357125903475885393023418291213381473639193508743419428466274133401720598283366777297376027547255834273091655058056704219224743317875754528320110985373569573955205236246315777423286607304178865615279884247760245166696643296924904639319903038605059616102985561549497327866771906337881676397109182985782991000279901684684304793809183335557492415946487148882418040073074340647748781542118651537897574882978884985318487587179102555921229255613552395211259791176760904357398420451695197805937157866920292509456474291769324104952295300512883358957036949068149349732452216591157748333181168555238684171716934087076031279949471945577607816569670105903894963757760941501050340081696968341444274746618535458388353737726881252323134183463989826658033482029657852819109799034095073393582592311645305579210207674759932290058308285255835499836742078808207413807608508702789673150783897319052351540581868251013799252680649236300917542808459224614591249638761486462984728419967079488630159071983573920324039382213774531613687668020647751839611879077643458686379438844309627945126119080472768692108415139286047119518927234217843057284279645219181593308002486156650153783019752810597937209146659037759515665000033817400229723527784922170226029870959864684077477491499174507795692084479179997438423345172132583128755501689755846585155473921501305057294703481020780573708485664724511243673585006933083169771458007164068888525976207131306993205648675391285854837422031144)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1377628530222722974214832518348572996803641,93547390011721301660124997037046047809986431426019,309522350517445717101616627,418691412551932488555774187553926039221582293611815397257297617258795255051667741855528267196481013247280490318798335]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11466809651274369034338202701950008416114434839829995162761803029589402454674785403850753661255102699461924505359395166116831562122745930758961186254487090760957528130354519789051756518162977433743810062704999390636219196410415754393527649349114928652953773667822921373926572765495938168341720484089801487606177156106274719777306940885138430660871513100755156814934415080495694558292544053683899088037272883660290900596574630402601096740982674244691029016548781542560567415890054002864027310913108054419371026958387318473563568933140433429302855766150611820150831407302179905351751354697420235515839422776145204171358610003979536042348330604423812193924802667276219625752451434145126716927469302831454895072675180432681697734510929102700305778792581924972946460827550092483393278182037900088779995645752267729304862020382872227965230210050263345758806950140812758693762486817318480855401185470648649576617549859755464391086972662793217281363223408974892540029577217384607348414828620064514386238880711865597887654840430526408076045357568389735109395409702432093976487548355456121345042169132405173718141289725808300620388097736990001084503654156302236737904188427144759171743413197825607266765228534773196432437140064863398611242006002341860000826898247469574390677269428999333331251197905289023283801261125659808583786969441224134141040772525569757515016692740110828375700130206033997459467547414603796634998698273298404619297733387713169783432844609673021392703709742535866995955481366075616115452271816887908403004601790242013222038405204177654010414068494281430309550828551472287956173321917073848515579713087116951830680955719137027408198914721009171239174415156616141166337016877871301006438903700500393133548776722322150956263780957853496561351783541153609548720185264348867655116406659653389430864574234142966885725379320547367904609915409056720562504983368202619456113282580654105966588954997053479868669696264994910072001550687199656992766824765972519384036468240794691463016776962366901611637325016150439368156882199054070356839183485678676774714582353102103998720830020367342926643802634502838632173083712888090759365286045094956044632690485728686215294881372246247492182502448429727758616151762481525326088981302014553831417766969185888514594296424483655725682617027711742773709345912081294431557177374436247822511233694540476324655896390436571885894532397865331886384129816990371992323768877606229022538068624809690353208182827474880545174340965396585354575571858983666210401632671462376268002154279072332416191156214280628339891771662877204588054410840015051901097712953180081075245669978510560996085842409942473930764415219673226476367412846570015516095983414852261712466913236315263009283438261420396369215587426983383040512892322327687566418189781651046984)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535609513438380717715827433017,2307798317750835230902869434012,20771713134087214659384079620972263,11419359132290197956558227176238834045418348385,11151712112846314364934975364545932863846326116,37635789863667294773096,36306507388855183974250,309521760131563365848555371,166173459731331928607828339608989146990,297423794045288006176939887,2476149696628070683185024573297,2535609513438380704521687900018,2535607094700991528149591105395,1742394604828461926028754881976698865065844,25680714304861597835126,302267762492004611255803767,4413800345921789820,11374665109683054191172296659580988846609670016,17687865733289146659803410784460674,257528356446190115056557955,85080896432399606901774991719746805639,10385831803406085208803622436249480,3723878398533872664338930376586,188614860271737040517603211,2505882025615091047742397357965,34978125583382422364046,1328614575402279006251232184760380370591631,25962752079892577376412470936084368,307104349142302925967630225,2387025270895963620950886195092,2525695103493445145635467239317,217629079942488143663767446,2535602259293131190783443771287,308312833285020260097531800,270830672082147016885280666,11419027014706078828016956923274631817078906781,19797899940475415060339222150619042,2377133843234203759587235864484,243021246520722781740605350,2476177510334736138526879457191,36601078573765005451177,718434751326177087312998249766098600907937769654624204,41965853330964990413690701753441383573344638264409074267239167344041598975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1057041838910001828407330559087255533690501650327785554238544010093720909622340193237920178348865492748050472502563390938437288619668207488308898630149133225271783979581492358630732946601514307689440370216875199566369693102925797583815337586323106402501893378975038239527721523788283618650015123576616117221868059392364298708152133107427308202710288733813667595665041879416297537428669996107501290691705372680228173606218793294208261076779993299918177137103796531656116332216938517825439142036843840520600462302794539129938372909733921331861152596822556254341616279556482890532491170794142025810277030530409919923167944696001641705573442267805090705176158420100442396917919887087851679611052333683329662715021951009278149501796654169159134855140508594416823597760061314682067241853790768304700707434612560616703690348042476021929409164475783294672286413132396134344130335957420812122906927537562040360220970509237618671144721073509001880174540143273635301709211446534491106146414223344737392666756732021154979127435350776806262025834794580805495433055768007991426809623724516930724474248259359565955546337116345747698832563652790443521769517709940741045832265811009847696396486436565233624782328998277522645519956755652228643267379135841340514408934464121006207319411510618206778901969379407737551861818020842645832697180319630117606155445226395504195122091662383445044476878031713458744885106199710012964151361860056027008621418446314871968473237660218773166124125526027505017471320636376615443499090731430674670787552750726807982051948443417224006557370544573674637086019370849288495747158295139945984951584381126482831831928681104269481531072849321761504775146148810431337279162580819312654594830765037468863766447690443127227149235790950742693757562699069465418742413832175227001117984785944274940320760698618345276604568850850491785251252338876264220580104978454515871900198396927572729697859466549803050043532304351177791742453019222539521355823078467147293583873859906376552737901098472696757939482962871796137868638690984546414608522844828072609187767406923331812688136406973823334075302153308241930656336901988840296152580480758533022857264631602903739443139393674822633826466095102812155668848851373613679127109053292822634107468070389724995393586841967736546002599849048621936550471587915294461638545863081941464565412811964496860829388278122330536994855906092631985594377066809729507741709748098007260204092478093141310248472488379664669847210999505078390552671019876489188337764818173835627172066747242184675201316564036676135460473751321024143891201304622613832368165388552425696722629703452065590269220386002572805071814945782099137554457720244401073647492105513187459870123785150335394535042153020583526494374113383569655205006208905025619982029580738613219156689419950252549454602520252681096467975314733135234177378519639852445501341009315303531182987441840884560316873402445954409872493529)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3723878398533818590357076353041,3723878398533872664346716020755,11240925980015937196644780304600104257723441173,20284826335851861729320266833141782,37634654943364911505431,3882326258719940343936451813403,32616690140372225663005,37192960029470452228127,32174977212080062177312,3050406367162404153155515981857,309522350157142350796529710,33945143977044304175161,766340952269140856166859102518697860179190331168661770,766340951867727442593307885971054931271519824061014286,20771713121989249041579839826305307,6277865060162269746391987030374584498526835518275345850867,1897368297227267868894783320877832492896197384874052479063609357800197216369779199]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2581807389681519047417232861654392386277560718795763178041128832241597503537271943162356580631512848167643034509090481608895001644123274948872193782321559189491615101474220358147439959017846504687556337267161994218442416544208221255464446193679602217919497775836865079504949158146611133938113168579665934227685881292139510573915639273329305247588289771607358215355132454142095690429651083227083928138052949636675961827626867679238403673798096321920092802391009339856672912886896802705498052188713670123115130290948555082572937759744669286103492551624001454526380669019288822128843827357924666890951721262206450704573539569863424857418810349369278402345083513650748461128033072050803637014934934721434220892802220266575235942938745827499750952604212365508542863429215458116294232668670737758829966817826444677753152005021433872017166950125327628933801660047495586517042034778766972262761732506233818358028910576803262107200021138087793500310605997605264331329757435175896779579484830879006760925662942909855616950397646166118471378360324883639206448516632684755242795617412560045840549035606399990929677230991178548064363224719054150272864408176218332496160834922470177702847989876909952080190376643792002371725334465158129635136018330692212948397561259058675173466142235076861933693214771349879204288447824553292158532167527201826957102479566437858879548875878766374593920179185363766402973830048243588195097255430079190523219064796969068565248373449946666708018811986345783869144203369874196603026770903077799242740920323937714695720634212055580567495291357864332630741369488350328264658862635185645978191017714773106284443025639808648069406132884966314993552686219050547874250209324539927998629387732644365061679640695310257784420340040220875598348691410329214211516205037519642824863715532816799968593381862652894944253304927355577145856577167798256751035887101346944029781565838568466522530039505361835642347308668007373505810298686296167643461654317538202718744398697049559970733320594111299066276213940298461919002035656439188604302096174603898047110991935497823257509373569848055587481934965042172283005676301189778656767266792231953674602826078217452579015220669073557215059021086365495044873400741224145843647289109081090680580694665625952907803742615818718591192016070131036931652567612956592133841097449222086443536381610650993362123159961297332771953239637302571335422847778199550393237251933237559050387657878067057779075306261072516816136837108858189701833817812334270848683324003071036557874304608031779627961025519490977362773963396158406315965471961163561689705342459179079507422886982221865827748626707833451586081147550147117864228180119351778358910809581796050359273858526437459148042561980883825823232158928099721999645645336671308708606015946614846697439910723946624288048748357429483379697145676509763385150933424063187087524960062627460222746627092)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4017553956854800909,93547479214702095782617563180066712356022131761711,37488324131594596033075,4594082886394815029,3927605124642087478,281713661888771788001649208,37783417958408547639865,2525689065948707416133776319035,2387032527107626828289685725758,1604558904890050121407663055423,19960278086147424687326398017053248,276871021877967608932835907,151133585935835589569192516,2535609513881102575493447623237,309522645611327484350407238,459410555597559907776635463,454574999820965605759787593,1238086335987392014447333909067,2268167311384726566704895468109,33832327020622881016240913838645840,10142403264408420234480365308224081,10385831800987052239343518724792914,20284846158609854566378692655391315,19960169089388443691848181800870487,169496691514600756586147933799960257114,696981374102783355927101626057038639702619,691534197289090749127813928426111381807710,308312981777799533271425632,2525699945690716108436011983457,16552139934422512410727821809164902,2139382856949714265776266060392,19797890041790804217986280237179499,2476177510334213606610425717357,308311653576219420471173746,285340734711847580704875125,309522645611292308568744566,276871169560024181851693687,37634727007558166061692,275666374730057602871632509,37488252021223999971970,37486918810581583504007,163512407106055497606972960848680133256,2535609513438380717723344642699,3050424501049698372592063324820,2436547711122496689609221284501,3842681952546502449131768652438,1339504275514120314093336072836346551313048,279812878904908069673603906664735580826,253902021709162212166836895,191033303629931729860305574,2218579583702166693220635779751,1339503611224640976504080513083081382503082,849412585440368900802466848523251121005228,3852658010328423739553097851566,18243686587591431418082624043614464056018281136,849415245194553544443146553105021904560819,295009779797226828402893494,2436487257009934314915255263927,1198462580961709028253224444601,6958491356401762521767549457091928376370995898,191033302783254999914652347,2466273990020326920764349260476,309522645683327902709424830,170161711735153546822488256557863543489,309522645611279106643567298,2278081712621898119304597873351,31436566948994058134219,308312833789489389597860565,37635645818847963882198,3763492480381408787072150282969,696967412583883564673603673563082477544154,10527198677854284392668885936435605905565688555,31436548934595548848881,1742414544708771805311025841775600055755513,10304702164983951516895837552583425,160191122354913103394209757267808363266,10750244244124115613545492433071956251523293958,6958491358395361057160304187082307336793105167,257528799204034895367742231,257528356446190115055903512,257528208872217734170649369,302259054529800367040471836,297423793973223808626893598,37783526016212301488932,2535602251027890870688748020517,309522645737428272843039528,33208012896797813875497,34831578539479455081258,151133585719689195734475563,309522645052762382226629420,17363723554511601188132184617001774,1257898213499882300444222694191,10304672454427731124352693495112496,10142413171556249846133802480870193,85080409446521439331226377345578443570,84416120105873029470470410794578518835,20771653702081896955120884990747445,18256159472128042125131809941234487,11240925980014070888059227407093897794211849017,88063681319885046007711031458710537396011471348539,4468072241212072765,301058835699517911549027134,2476177510334555939558418129727,270821816563995774673003328,309522645665335493895430977,1350391974319635105628897405015224504066882,85080409486188720408187519901994623815,1393966071762314178256938989644094079116104,3723878398533872721526152504138,286547594045645034651263819,167502200929530090801243688399400018775,276875449258699078823486296,259947093583189105867465561,309521760131525973862294363,30911660040108546434440618560201564,28272950384702914185423813626637918253361854229661093283747709821060522866,401548914379972906466855303982189423863069547986220935407662408568,166168672528053819742415013560416150394,257528356446190116398080894,170156356515389222922987529998911284097,2416730996874286876269943759746,295005499576081594338943875,309522645683363088960824197,92815345869614391166570532296610657326187554939782,37634672962157171811208,2387028896198043255503705383818,222469359995293901565764491,10750233357081648259455454922790413838463148942,309522645340992756230628240,20447154954256502023191889649476498,252573441607618231214372233678394139539,20690494353107233696643382552437653,3451180919510107857306635109693723459055646631842922361530214060532631,37191878787283050472345,2535609513290716609567498675098,3723878398533872699523302990749,10304702164991035066639934303806366,84416119897888222538150001747999335329,18499102658832936652349835133723554,167502525319324692124102191981284434853,20122408518064989369167820253701030,276877220794718876200477607,297423793991242609478181800,2525699947904433569438148830121,11374637887092645672314116789287908879299912626,37783526051396674102196,191033303774046917936161717,31731822944967077962679,170161873370444515345476379859546416057,169491742517500391765453805984781575102,1372183346196477345108314239945488423232451,1372183346196477345108314239945487617926084,276871612317917347922944972,93180944319081497577193162965064034000195044647892,1350402616338675437877422097699664854393816,309522645521136743473456089,466979008735815251192287916342996026434888990766965735,308310325320554328553399273,20122408600271945661452939466941418,1355848463680686174829059066782511478481903,19797969280834093634738913020617712,228514579497248394639713265,91354825546755280050629423122611696372156126012407,1350399957476421571868502208374779504010235,11419370055888788310832240591279223797963170815]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 19453506332084035276180162870257330178573018080997665443627709281602150107259221819932603420258744009014708317483617355830838170644391765850077743766200581475922856042556780363328506729265043661626033714330777469691107817044450151537714703213237790428810696463930832444996216119103697551639868600623544207255184002879583975643656469449146293764255777828361016402577928287291216174389856035567760125006129935942184131640919478561384171112908425084252794287806865280271320662491990557882989923593252244549812881605929394234716436008217775816162441578660961657870895852899116770897179149190099915956418678167767024980420602816923183464071797763418126521880106676484932705959673141848411023129177187750109800197897235221857733882505324346397071116611499151157745803228518109127402775624255831294402287245707209339856490724296505872921475977364836284580340807614081300033636019869950608573905101983775977167216382092814803719644587908119025239098177106996288763437866860292084001090407990979063881863318030776952893226279531606846584834840003754660941883123440128421969839147063951056635812928634398188711680018365930668022717039100121967316417349645354828520569637973370002998198620389087154748204742227630575509033303210994552302664347395874629837453772114809553047247263648316292424829151875177990866276746340724028191236540898129736240117098111086046597884247712147983671701243793300123072526474058531786811187610761637572552964806867293492069769776972578047821688524891325938502515070188469241902103328909617487507214461125962405142450866217227345178214145719011453578217568309545800386547115723447566043980539012192833674713672073767201471906544864311973693073094366549234833817575147844074851951474923136843518349215191074726828242985626597176585564609472182740280590890248103595284326581970407443609569384614667206684351923573188191203811041295442170103950900482548112573571240774244879972117033028536980467194833099591555906101915130008702633710162050853440759682713257702867361847774452874687628599643061478818464305211850989163098044352028727745942662463778029040637069506432367372988116886391175250745575876042888769697742586575163416110772594492107180240436510099722931096594382396251454697408335403023715907591423614448399754687827610882357906083335915902527824716111457391768041373431187972102819326894317122997056419997651301745424972891861147511633753491163650219730684103721917705628480798682269182075990994552334877142167851173831572813802864541832020578206075620929585863292161680161097733577772586473721450460193112375599983072800500579516231198487245539520397375182446660462243577894093180130156665758777866192566379003008351609571532978825390699413901975824094221396705852368696013727158468932990324215622744200413129400892581126707997990568984968666697967507580633774328295622304354228291837513825931165285861432290519075933360323817549469368621971212213374959051675961663440617914536854049005437024613710791624616687708596219938321567412296853028891652270903864344501113740580292278129787640017409719132237389254561393936501945575537210701540218466506411524827406156305678549834452559458139251624165994196028895971202104445274158894359160907059104524909889076997157538898054839689188586349355690095973327755131328369244031879123804348214001739282071735464947195738624169252570041900864892355308303597924512120370867615848167073510057214424487169175987239576653343711074213151643937248199311210285915387240085260644475096193138313233378767175892446078966180257176878304345277773434738795695393962792469201926065249418572302156873252947194010338549590391363863647440045994414720221586785993951975290053436587885207040898999608817754992243689232414722572704422974054226783723929432166889224472399036833256554726989022027607344261656759138123860)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [742390228143123239760196367983020083274037944873002000,11240904201946077245576854656297719891614704658,766340949593024205765659806047567586382422709365515410,93547479198367212617878394292471603922558153270527,276871612317904150830621952,85080409535653122159773757138315388161,2387034944959824495105736058114,93547479481510056414256667532400682546773688722899,1393966071032137547138609576080017913161206,33945342142024709744120,1361292981389320393919099802024787689317883,421298585929081025733453790762604610344857540790671839560794482175]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 971116542844697710666008436235452513720541287811113072531726922611691711237708883640034761852977788745041038584238371828390103254209422591604769344474297141781501431276984607756178638984153275235723099418619274747675420081515715195109022181309782687130013936683390675567731217288155644529180532973340691232648098284116575053638223386078578177433453868506499791413569503180646605858647596760852296983215726478095620392884518590874239424073967907991281379153483859250362908276152017575191633962926365357630174408885086739471078815621251708151470986837074290857062339933913070186204320402038981194605599874735689558671649423909780264653211820301152323317247595045006291243887312311066100116462185590329387732627967178955006171458894867277001655756697198135886377991720436262380204216844948919525275548532338809578674218730325683595747101163993102305076869020625247247165091429663702011673838103061580148062785114738537476028576254012177369648521042921853430759237366521942947420634911422156891276019942069655689717158090019565130321333924370675874022416550154771098537772819026398217566781616909424572213570484142402459294861001538515866673441414181386123118146210761169604602050779629654669776666153024924867551123115420548848194398077448247446330107205217555200059033797295848144312759368113407507478531532189460762837228484139071327163114985629916446114138975563793321655526249742776027780622621043770303493897679945056619061850882867111534639816723980669850662356704035343617559699979544396004192411454252362069041220026680653925382276554465701889347275420447246425899618613453201992377863403637480895525170353009189206487431493925169173185815579484539123328055597585700096804313595666231737411025017324828830548328447421824974440813769234505353127398334273174747155473166871419761434444831102774061928036508891661869396638109276425902104118999550187977987444538461068956850896187113234670397401866722893254901961859862123263553050632194225186673913566449867718565985400414255332958961130155077927854174593608316275922839044388893381549717521060119151521135344090759971728386301878383651389794376625062407668224503797689161649893032256189019588077421694244453047747011400737953554852022021228631678598585294447232537173207348591148375367750591221897413056656924886394248947679588416081486408283451522938777219977900325407203376658214037826160646513140695819703466220381711221214000580514752856620098404728258426088367430543374290688975502569698287744955648375476712869776275742709791782476436351770711496657797995430546117863184473225003775357909177924157545686868385007420633809591223063388690394549525370286565349765052732093952336343161571636497181081988842231807917232353152546034497209439054983984457413020684580030949629301852831775850882235726894162665906445896193500149528937386879775543313631577214707718401007615852039531347958295216056864309892742941282214)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [32026880723170248697361,31140950614475461436946,766340951912530382145590620425425947062002028037154432,309522645521136743473456769,2069065681615862216261681366424210197325450,1339506269924288856628132007906351757797009,1246924871428073599037191402203115724613267,1350399957476599840070746818299734034097817,2208752234274979763305977882266,170161873400159912434469964320013690526,37783526022810445784747,20771653636793704553844967616685740,37783417923224175552174,10304702164988673973479291074094770,304677644146900954252748473,290170534095339431124182714,275659882268902548737271483,34535439787401395218108,304677644146900954252748479,304684728561435151879808706,11240904201946077245576854656297662713785919171,167502525477800362327216087286110660292,1125538955407991090538327186141788566788726138115761869,168830536261553556796081254883458492111,2466273990020272877568820815568,470295167276418912981231315,103689601367738284494538955503528748757,12657273489155673152846862868162262,103689601397445212166333037499316840152,34535439787402737395418,766340949726839568651203325195395568875009588713105179,10749961098618780020334642410341100172902016797,152215023827184312238058231641702213406,126291994953408136719734472779670136612,421286733338636213050126356163784601935488022464861000289263429435,6277844119766943884576531161282005134539043008920486291319,30830530399284500837718460707809144,88065688615649251896515383645048860237034720995193,20447125229176935561578540681799569,528258391146339671071826509117257151077856824071123316141888251800,754365770552144119979628264414295399559694920161568691,421300191542908439015719167655862165053462130703163538761080252383,1897367392822453519068055347976006649099160933805085709305626292961484335284627441,673529383972911601308606782018220442547777152417146866,231612230569147158089901663525112167035745251423589420271288184581081048950781,231611567637480985896071378234256148574479897697861783112410520022052135380991]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 255083784819605868787732780932851737541172874924233716242136885936025807895171826835987905191568690047321785815197192645703271631826256095852152368901711882926330942508630086679513355737248938542414718163377488918381861717254190565479139977765988350812709243746349171985711708596353689545114425242856158475078763619843509227991059349373155775069099596317578627201420518595125182587425978049462721446195903098436432224842089016924873877488511831321588066401879044238492649880292703299453169912314569374667261098040291010926134420292870340966855416182078362267412200670046558683281539299942006131831797594770683456564736927737170392180692827413064932328171033323097725084697525494858505963313434440505587499756675260360735244952903600734201469812121923504039490189754087038948874221831757362986943988752569409115033913231226697057080668928008997588414051086586658469576743005018057221516381452845134606210080131233044796362694322008910458407453902222114505088712827603707939202733507043300321374466353000117461246930057637750676842485259487415909456394769806598057692479155267465000274131783662630305782646714308051245373904391083278363065834932685233625909156169207608476487277964716732176733645030809596014130001604442698311792892658004420385094373525896329419213250779769005518867967835697918315835134595174712768994523513207297051489955747220982779143491611550638399688116241660888483291679697712410237576057733909430749253477413198338255300191642370163867437580248502819427171172260258987284036946452091363803680059974285232542175717421742990859800399479333151243329260451205753293419099784569140246637221375813607876274890900871029082037655260589302212450289704078803841755926518537817701549335696031319253051187633879413845894591022409787198905436560233899557070628376901354158979290689321407437131334747929585977139436666806279224341857142332641535747784867132440398062120341498108628859452375877816739553985686252984579786486017118827993046514755961419403697690210217587111360173229891176910241702502470497695673010043150265949003246776122492873644278998680500139646101152570434165844605020484996707465763917733819613127888624246104758174863472904937906957776027393553891743932420571961225467978587951919115429639567104858869094751747957434213253637693590739558876172958997807940024897829494851295161224603003848743634094640723383880248945079834504698048043144705441665127231899387726269892169236608563278500493957627776069725889166148135994528136432482393254130479594317169649349562333354748439299260076985604396706181935975222166663172018558480684182661133868720316274573858363798700961937534431415311121042834164015371626599979025100044467446965280927374011414464610812348702577430660949706266399369858304909394243187178394775638870994032653806116028890452417903737505508019775553257881634522237497115130123646524696696220065022617887513100751234002949905215490419973134878263208348367221020116146931684816268747355392958252611926436357405464603193846648748254412271356312883636525292831702087525161004501739081015002215430938153234419171799176006958027002060324310895772663619426272)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93544669304472197759362541449156136394941604440408,85080409535653122159773765935213783394,14317927847324904254923858316646093473595566435,20771653682732590100922531973048676,270822703088575216857524581,19797889998264751588655474400471398,37487819466751489386858,10385792173607021534202577307347308,1393962082374148834315056185921754975054195,33945864616753132087670,34536232493501968689532,2505873561068372577624974567813,301056917940763950630971792,32174923050122514114965,270832296386490006026201494,20771653708127116889442941924157850,301056475146855184633571739,170161873994417072833907209797783923101,278086146560290297763211678,257525109368818199826409888,170161711576683920953522610655330183605,1219687656266128356013880578235401487002042,14317927845331143470183183605634862644076620229,153841647000002974924865668144292471761146500491720,170161387008563090126349583691205716425,2367224277700580852878193600970,281713662087026933195385291,308311358410126099634596300,308311358338068505596668365,766338758946249090283011886197731799910345470483769806,11240925961404878947151410300264800179232582095,20771713057915737862072940857534928,11240925946116079291624817113380042154594576849,36602447773617727252946,766340951377111048225634176857266620516061846430427603,1350389320082691781172068137606240854223316,20771713057915590144005162836830677,20771653708120032312829740883782107,1393964742534358035231750112592326134999517,11419027014706078828020588423099958574248241631,3825489046408490016249500160089527118792211530800216025578,736405378670589782150498047609630742251907981031942636,2367219441554580536592465537517,2823699576413818261724204362397300385176164028616610720984720225203925244097473023]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10671792358076829402074347072453154382616097050438899869399792282157693875011929847867518898668549363949371360104991074966049864890064738819466252678622215708995556109316506439633546063935972041273092303287959816665181833767154959964835143768569619444089491257866481375999294199603370183744389484637054222238774367977552633356654867413112874273210490477791452637421612409096396035038002786955337753517004254051409205103924755894370880199928808030545356993886264647312479863002610281961831564617876629839420112119380427039531741127788612963778620161337730426002066185695381865828390504352779243416155734423000108016173181168351438742884017740165306236303718004794415569634874797796565090254592679259952744874505251971848305100263060875421438461491685502534419479074176858152331761526683067935541162846684408542166755414765875049409456311634057801169588773339485338707673879429098060469142686263316258000629166799933536154111767983600974775586483643923512762471984405685507658088779591484438912329408023103380183532629413287086536385917821458533002116564350710365021498996998324790115635189529745326030069177057912865571672564047321568253318485697207225287563290396321307407665444070396079625292170748306782106780109547608282774383516716751626824569652838277274522747769172194717394296295370990949435243454790761541599694057743375200657110194197988416373725311741298528022657370850864167107047415807357191719682235485138942282707847002385814845456034392791042289300491052771664445716247819970507984835707899724401748434088678398324113218698176686599835072493953877157787425082350883759534292976785889627851953424567852166200885093113759075517485280857908552158495071350159524836943029371012327201156213280039730617634021372156578796855987759152664412782934443091047610069012066820332792068185208804451788130383858692568332963445347643373508746235327493371929445006118009493727449483937374011283013642677802927905527398075787819121803609382970123638642458300229073432473021615257136205500058265967209163393398365214439291397372227103343789284516978110791627477284015966483158998630127999859782901744500515236980799195154328711997821113535451335879842387375241712243211842263275607634519591379077296430564687847071434873044488031866451564974817008520120677955455685714304403505302695366388515702356241289000227554875166719423822336966234906121577381112067913920295698391758174517343838964532663386522488633958917926499755472487706819159354675976906648773379624043118646510337406881133404677364661623216113655692191060909950994393977147203253559876486684259264210984705775034287028264229398855672483714102626755961115587632170547883149417573837980798691224170334041509747144382394805142868652334502097834568463539610664458523127792554553422457064580061908920125877270462348870368489420664540012603998797702896376874914083629956286304837252245433600641560221910315609328472405981384267207052953162680474017726429975685262230589807284493738714956297514226376194956874031373812937964904172452442153042468347870670410386147836567410275580028707461918403099751958235972029)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93547211605759713415139894978577427661334690802314,2416723743319369188481472014999,11419337354218715016496565520263958412252818073,93547479318149929330875457002194070601153851042608,90623271351307884508756814793722583771283991964509,93547479323594447201610472417608064320062142426043,1361291652891471547693025287542723788549052,766340949726839568651203325191762445736204345103231941,766340949726839568651203077551763694632808825674935249,6277865081356586083012800366786623266492590727431516466133,28272990831205335733484664174880397454395545327491818056372272527544560639]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 13994947751782148066969529265671678747351081765115918763664006849846505453312502972045994236554801015408054181353533028093153976997189450949710207128851416894251785527201873284658205359556581392570120964814264693278736913502603271782912672039906106491913010491185730833677559716045843964185233541217856203541024111726283807559318394343745101902992931118387919369441038718463829863567100456825739652014110522155406418557385857259630804810283478788040024843434618017190869777207152369366720239794567226249040460164859391173106393160757786909826832662408289019161289970067939167654912628866559318162893604298450927468768686079785756935349774011638407632106811418068732701254702249301221066130543909459698347259402848277089921724117415355365907328445931694386736064919334456611646209284406407527679891710113516180549652857216333538949208605302312995558672281030685159643489380374675774187595080585394156541039828433339717273611594654911591835934189685489121960995612028903112264027298615838608869496400077162077049240491579766337753675956275711719462241363572359235177545540243086467693660819632798318095466384173471372931416310943348035594106286868990242118655751832151369783560501224897803597773022006262912954730456486364110876672866360566087632702878633332511528358753626710044602165898586161389607008448123928709930909396322906097857514761860627421761290161090760385738803516168634133765508078640254317804997705092533143241086636151602615014776135768464964700384404028610932610713487204356115163544441632688361851524569899096571843057789505452184075580590593773839375255450864095649284297438589727496372574067415061433986635121299044716104608330048777373915109930442248938719505511742826722062077775692703700699145703669291722728990733407957033472079632076834214179475906992667941976311246858350078381453962576155888641664948085882886853043012696260836409741978934871247633551288521244803460829005167654420331601554170764839237477756992760579023246794328905554692265371363922767169352056540666241162068286084744735300299935819687787877018583840583609618459055250179641636672728509568969939335484589050321571533636966394407001888890737305948801617870992797643688350336253326210352707695892721242112531346654840190568408134563503088087096852202468978014313382745282611760503709823196431845102252306639393475297052939547825089545464642749459159382419893725213023332253133027825479166732799755101257389367546059401464985370582992505688430804512608033923819961551796434580326091796032990865672147453249995397027574129088091633709846241389692704807117244704381698833737534449988787298337193823763083820747935102529708927023505389196853834298493764182775247688563306518767154446123811410071248512997503767267899812450663833248850347790544328340498120926287585211121054962666776365852162886812330645560571523995301932404213836788516185955093294161995103193947526579838465229982408)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1393924196131113138185662624029679230528635]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 124 s14 11264 (Replay.Compact.unpack 124 11264 650079427752849225354151296218394495553035536526598084723646598256299350027940800306335372133957207288087570567123934065154215700670959512783917221974445681731290239253050196244802203147534709229123310137525565862637768202197553751575688108846975550397811030272245994778684398358427322063911555482958018165232585449705162728265031720108866667063218088005323963758371804768520244325739932791481664873062218158250795312258999243178370783157535647068186435535907255416132914561976055078257864682964325454245095208241754172630118344955907699164049057567622700954853394600740721846288767981651870944173975903777020313826905847292412675980585500653311703200792562551347190797403068187338305074530638)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854647028449655164394829361108626543617811717029888 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11387
  rw [show get s15 11387 = 115792089237316195430841143854647028449655164394829361108626543617811717029888 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have choices : ∀ i : Nat, (115792089237316195430841143854647028449655164394829361108626543617811717029888 : Nat).testBit i → i=28 ∨ i=41 ∨ i=45 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430841143854647028449655164394829361108626543617811717029888 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430841143854647028449655164394829361108626543617811717029888 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430841143854647028449655164394829361108626543617811717029888 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=45 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
