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
namespace Packed012447
open Replay
def s0 := Cert012447.trie
theorem start {f : Nat → Bool} (c : Cert012447.Roots f) : Good f s0 := init c
end Packed012447
namespace Packed012447
open Replay
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,151738241945611,151742536912908,310099059052557,362875617185806,362876690927632,362878838411281,433247582588946,433251877556243,59379802542102,332092513292311,340888606314520,464033908625433,340889143185434,464034445496347,393666775060508,464035519238173,94568470122526,367281180872735,376077273894944,499222576205857,376077810765858,499223113076771,499224186818596,57720213542,62015180839,53959954472,62015639593,57718050858,62013018155,178140481753133,195732667797550,230917039886383,195734815412272,178140479787057,195732665831474,459649822396467,477242008440884,512426380529717,442056560644150,477244156055607,512428528144440,459649820430393,512430675628090,477242006474811,512426378563644,398961164933269543421546558,58794086463,63089053760,55033827393,63089512514,63086891075,34536232497912903700549,178141555494982,204529834561607,169343313154120,459650896138313,486040249208906,521224621297739,486039175204940,521223547293773,450852653797454,521227842523215,486039173369936,521223545458769,21745864787,32174977212080062009428,477245766996053,490440443531350,543217001664599,477245765029976,490439906529369,472846644777050,490439904563291,543216462696540,490441517404253,486042933760094,486042931925087,490440980271200,490440978436193,481642737930338,34536448719079703908451,244119231500388,512434434576485,525629111111782,543221297156199,512434432610408,525628574109801,508035312357482,543222907768939,525628572143724,543220758188141,525630184984686,521231599505519,525629647851632,525629646016625,516831405510770,31947657331,33021399156,31410196597,31409672310,33021464696,31947067513,31946543226,31945494651,33020809340,33020285053,33019236478,26577834111,26576785536,22281818241,66311590018,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,66309427337,67384742026,67384217739,60941766796,60940718221,56645750926,302267762492004626020765839,274910391472272,266113224183953,266113223659666,266113222611091,274909317206164,274909316681877,274909315633302,257312834621591,257308539654296,556419732115609,547622564827290,547622564303003,547622563254428,556418657849501,556418657325214,538822176313503,538822175264928,538817880297633,279308438048930,266113761120419,266113760596132,266113759547557,279307900129446,560817778692263,547623101763752,547623101239465,547623100190890,560817241297067,560817240772780,560817239724205,543220758712494,543216463745199,279309511921840,279308974526641,279308974002354,560818852565171,556420268658868,556420268134581,556420267086006,560818315169975,560818314645688,560818313597113,552017925607610,552013630640315,3723878398533908715133967536317,35421856170492501987519,295012731564574974149791937,3367337155829698736959615799490,1851340786573205404646491160354512563736771,311907879299243541086212293,23909610725211147210950,2416152776,6174249161,10469216458,36780085452,38390698190,40538181840,44833149138,3490025684,11543089366,37853958360,38390829274,41612054748,45907022046,120960507810015,116561923903712,116561923379425,402469848453346,411265941475555,398071264547044,398071264022757,411266478346470,402469311058151,402469310533864,411265404080361,411265403556074,391704363136410020340699371,391706724319651455163306220,31289353326164871090413,33650536567599693697262,33650680691583862575343,394124871286943072905269488,33945864629959086248177,191337842970866,200133935993075,186939257491700,472847183614197,481643276636406,468448598135031,481643813507320,481642737668345,226526510551290,235322603573499,222127925072124,508035851194621,516831944216830,503637265715455,516832481087744,508035312226561,516831405248770,101210296580,37635807919851809476872,93181881081063554290827707446968378520659747344651,305892768649057683332469005,257527913381994995692802319,2079965361398734984301899256081,276870726549865660946780435,111947714836,102820909334,110876397847,3050432971794649084212494340376,3733767402735228284338795843865,658865096222756303902982649870322852565275,295012141304800008190693660,114094936349,4209126706414113260082641113374,25070127922850040749885475932115232,461828554846755158853521698,473913975381508598435877155,2476177510334555939557612818724,494455678061052546466844966,2535607095586705494856107430183,24339961177119318538449310005236009,3644784427818549221701916823850,2416735834053376898483818205483,295012731600610359648588077,2476152119350389026210031046959,113021456688,82956423473,116241895730,102822875443,301056917940763964056211765,24989077512599129068293972283920694,2416744296976998214624686018872,85080409585215455019622469322819801406,291385511383846930658562368,36750364204313750999362,20771653705709708026163038458679619,228513546299462681098326341,295010370147117758516138311,278084965896596592349352265,3268312835528038054057002471755,291386101679666085457367373,102823137615,102286266704,113023684945,297423793991242605182685523,308311653576219430940381525,28042366043830084112727,229723062631056051436032344,478750269027835068952154459,102285480285,3819501137640591711,391707462621768763865960800,112486027617,301050571450086497807700324,308304126367774272855937381,2525627403204806843238224007526,2198811231504886504404969623911,113022505320,2535609513438380717716632736105,37783417958417406103915,309521760131528172886528364,170161387127468202615645079795671437683,470287788290532664729211253,105505984886,20771653705709708188292620749050233,67797605706495997883648211980384342397,301058836672367999631790462,309522645683378482124132735,301055294375075096216506754,302266286590364541470970244,2416744297419774144189433155973,309522645683402684265075078,24015571433298488652639064568369544,27009186215327559356809,302266581756288517379789194,105505788299,3723877189608053071708579172749,461828407236833154376339855,309522645521242297663721876,111948763541,301056475002715806500065688,309522645683343297752043929,309522645611327497235796379,309522645665370692764242332,10304702166201142054406405964435872,20771653702081897369456455469699495,301058541308290038167736744,102286004650,111950074283,102284038572,309522645737421677652578733,82956292526,3525797111177821447951515521455,37634727005355653271984,295012731672674566863458737,3723878399419406515654096589234,308303240906033340366393780,1881880445346907620353327534517,101211345335,302259054529800367040696762,2535609513438380752900200042940,297430878405763610013012413,3050428136091370625695795515838,2535609513438380695726400180672,2535609513438380695724521132481,2436495720376259463441191571906,36749283289814641971654,309522645611292299977789896,37634654943360616010187,114094805452,101209903565,2535609513438380711117683921358,309521760131528172617109968,302266581756288516842918353,309522645611314291016176082,3733781915305984538622387294675,691534197451538212190534726467527252087254,33650104160455031427544,3525793483219698919142050632153,36602664210315653419483,101212262876,29856974740725743986936139547644381,3723878398533908730519077163487,356638134624984820550341089,301058836456188620449812963,24989077542822864908519858592584164,70456386216624323759461067773664432616,30506011840789780536712606355067369,23041728506159402222755218484400618,309521760131547963826409963,111946928620,372358007887384040822149614,2535602259293131199580342620655,115170382320,2773248033166826051060619678193,297423351269384840449135092,461828554846790351815905782,3367340786149004507199608328695,3050356800613450062417428124152,3050356800613450082208637424121,3783298311641415349487571767802,30992789678531565930457468298039804,116242420221,1938453072505124126963317885601132298506751]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6730692629158254088008943133374932229951853747452930907287454071112199718007414325912645989702869993079388493723536053802822990579911293590115152840570322164911787595635478005970081447196342145109743138373211928281476364679683517548397247895912185697957485983534675302750994771370905614217628445594848168739744624410772685947129055353715277058481090704705804438139391602694890414730800560128197891014300461912525794293518066876060413140050305779388726217538769944959715289234345552138995969833221502520586405738708517592465785911597731702330202730324759759595530295322913993416089388095968667595309021520245520069515094932530386831294015880480453132283004407551667941938475839847653373906419738641360546681157417836026285109617227487015465841740636504630915452121400571531539914030253100711251365230585723161339563060329293332424279467335995787447904447833740297750653953414670885703949591451883967587522455563336703634295809589343794468694720868275997405635063483870827559706159914804323011454027866874072727386457368334987349850101202183021810992925345274236575376400439063288292207338159444640026235911108710516145842783413602343586941592782388815313547042226513440559167785323755835932335160571809204976786794808012543203720684481797303105769372073305558643601186644808138821939378509156963086068415969455700020794195737177608342129415297471344718191217296640388073073282141834885491478066802251937910012730699707238485175615786892109520252229289633421905139862750449809911457457513644290461110931353842987457912907758688763597467733912673412862464475261339152688469122019823041028839086820221295128459963299222454329975200638645818943270187631626330516061005380015885932990059451802878413520012099959994177484949437464390613692719162964463645994917720306872823861010989103317882932626876569314527654157907234328757960015822358033475122366474771933925350732885445178462822176124415326023654191439156631161340694968137651425182824182657114602359333995096856746618492066196063086966776524880783395581495365888847732413092709958971647360389846537802374098714364483491766942539606572502078041574041243130408883009835404862816500464416906544976886680083213063152809133836311606287638524378637378857256834137237731106551655200072614741426515911608379852416997912002338976911915863660435858215538742827510303361281227474649533015495335533326530855214691497114673885126038563497121326752103747864845372396505472544947319408303853096873426866167215852765970308931225426784689531201052419897448938111031190703698369017203085544058926234444625700580295365950128991941569440699645823415801507236491871594478960928499684362531427754236773887643519016792945025641486780640671969008495156410054181488864287721184924039539989862856344992038523808415113289998056065421055150095289629831955583300271856255341600990952855715754057846042965551172384015323480040209005618667007630562131761875451288892911819635673422592737315336540468143854314450701562335327835103453117148783720291454081921987559371978952664257663216362602319409801741306410896661307174467625815421675058401623692645651746280933002331787832675137609328613365126235340269060062915236909899070038087642116578531401467259664002370436707370245255556311953459905861872617303795334843603344982340858591462438992416681168868979897077278712753095584289686696282823353059305957148605737192412240807844854534125381376823277116875055887568393779373285115727028111991726268988715665231967038622378499694718368148917466057139305345094054996769708939586386625230846784138806602370470369591199327882733958663012525722333729582773044053100197585067563354707243392957593370784297897300716521356936800150894489824178597109584833051291021532349503403316672593883401309394819057123307157299810306279282628356136048944832581150898258471557427863727241931772233964174779401854557556233314729507829160033770224393687827964423756172322979371333839613033943426669393497214228352065878807192754486663191241507335340326283397278816973436276220534469499151833115765672061440166829933348789530563771243346617136964385551892030004234959795861403901713388137379463375842035554539750257707877881447715777492287669805395642991127537784779825482982089301303264901744608934714762044849863671664035847811781132516180887763840733927371380414753554041342254901571937948606094026627416272401446899734224092330963952916472307865923524090675594242)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [285332469561573081955340802,479948568225676996370371076,297423793991242607867564550,479958604479581744309408265,70457359891139638563532955323616924173,115168023054,3050424501049680358194627777040,116242682385,3733752895034952956850417570327,10304662541229516724192954207572509,30506011848043778176258150432543263,301058836672297609680687648,22716853402797709424417319644860963,3783299521304960605267365433893,114097164838,115168154152,309518217960331654812439088,2535602259293131190784249074225,1257898213499594034883698889268,3723877189608053071699988222517,27585315141253940271372237661835831,3723878398533908723922275439162,3723878398533908688737902826045,3763492480676610742045980365375,82955506241,102283252290,2436495720376259463445486867011,115169989188,2931643918988356115240303333959,111947453002,113021063755,3763492480381408776077034000972,36749337333016075899471,257527470516024240295744080,2476177510334501825987165655633,3723878398533818651929728488020,114094019157,309522350517430315079471702,113020539479,2416716485041508486718147039833,249922448552422044946299815446302036573,24015571418791378817272311907095135,3723878399419406482655862362721,372366714822651027402134114,372367305118461386107785827,116241764964,36749283289818937463399,163514598081719703039442622885966910058,305893801864919384413311596,2505873560773080511061952565871,34831632655246777520753,111949288050,3733767407458171298338078069367,285340734711801393967174265,189424401348636873194902144500269453951,691534197289090745499707799550777822417541,680645824944624516937202231289189549871758,658865096222756303902391921652823510094481,84416120145519756447639098199015985811,32470161148251430589082,2228553225847625515833628431004,454574999821002989960434334,37192743583977506771617,3783299521304906568672933286562,696981374102783361978372380764608531010213,696978714916565614411619260651752140182191,114096771762,84416120135592052156078966266611765939,2436495720376259463439580762804,297423793991242611088888501,28337117550869238256311,302267467254038449236808377,295011108088938300936131258,85080409535713575534448343484636205755,20284846164662158320711406885868222,15578703124155107335238112896848579,1383075706306169614376799877192346519999175,3773371812585659403318149386952,32321614270791040504522,232139437269527187454071500,4120019207563023184390914052813,3793203037191682791817545257680,3773395996563116707419159270097,3763492480676610709047746138834,301058836672403184003355347,32026394321216353145557,3486301506421700763513728799446,470287197922664710911759064,459410703171527897864082138,276872350151616307126080222,295012731564574974148907744,10304702164986902995967419068748514,680637185043761743939122031412482794525411,30506011840789780536690616122512100,33060384698677232177894,3773396000105323967916474634983,87700090019135628888795280340689106369635979072239,2466254643221995685269370573552,28558900523671824005096054224491249,2515763782460643948986347033331,2515764992124405384157941732085,2515784337298918632445968388854,2515783127635229254868411618039,2377133843235266664079709704952,301058983453634264909746938,308312538371322039957983995,278084522940520851268702972,2377115705658155273135950140157,2218658173032152683010557219582,2387030109256474025168583267071,2466258271770738362762127217408,2515764992124405432545580159745,170161387157173928150219507070226404098,2278072040624667082946726859523,1393962083348219515827364241484561250259716,170161387157173929478240947597052220165,170161387127454901184551946952273564422,2387030107042468368978693591817,2466254643222374073399976661771,3763492480381408751883483222797,3644650234838908650420291539727,30108185147923100734224,32173968282603196322577,33945143970446965805842,34535439789602838221587,29517817271173190390548,31583672463447323906837,29517817253581004346134,25385530408289024742167,360275538129070279925764888,336094070185633119124132633,319167042135229309839872794,355439244482743809409618715,285340291935918021595534108,272040779628476411782599453,253902021312832249476518686,406213243949297436000260895,454574999821002981101966112,308303240906033340366492449,279289906697023172663087906,1257898213499503969488221246243,3723878398533908715125376586532,3723878398533908730530352501542,2476177509596668168808595821351,30911660032861337989466484223644456,84415795567524424396280674722102874921,493256788495342665231176490,493257378863210619048629035,4159626037183951283645597422380,4278468280955347790035913347885,4090301392622498481251604566831,4209114615680069486109910995761,4209138803052015969734732485427,4248757717651027156438692467509,4129915473879630650048376542007,113023030072,105507099449,475112864947218479671546683,475123491568991181428036413,106579530559,108727407424,489630601404366731524510530,109798789955,282920816586847326348251972,282920816586847324200768325,282920816586847320442671942,282920816586847328495735623,282920816586847323127026504,282920816586847330643219273,34536232493511633539914,30255578934535570723659,34682797512225863111500,28337333750042583896911,28337333719256258319186,309522645737428285192541012,37783417951811477476182,36602663928806581244759,32470161148247404024665,20284796639806441709977091107197789,454574852247070182097589087,2505885652097600298778958631776,2416677798529620899475105157986,276876482852898319552910179,295012731564541987458782052,166173459780896683451945461498086232934,291385954105665107338072935,278084522940520860127073128,295012731618624756815860585,2476177510334501916163226276714,2476177510334501907366596383595,3819512132756706157,2416735833167861145145346495342,2525695107773648276458404778867,2416739461273719756116578145140,2387034944959824541287104648054,2317670402747001198388252250999,20447046011897116604632826269275001,308312981777792936201655162,1225164080801683048971092456887859493737340,3763566225299181169420174005118,155537688445777277531608459808732091264,302267467019820483630142338,302267467019816075650634628,2416735833167915194939288753029,2416739461273719753907621893000,1881891329073773311748234580874,80271872907,308313128739189992433128333,93181881081063554290827707444311542904916338021263,2436525944407211570107343934352,34978161647371867460497,2416739461273719729718365950866,295012731564508993519981459,11151717557364347468139342801340338598374806421,2466254644403037751711425893271,411048357058066173695497114,166173297343346817027320409715485774747,3763492480381300689674970960796,309522645611320888086336413,277153449070441320806481346283101098912,91546620835,249904681062567999344241789614595773348,279811905220486822755186768686405522342,696978715322273223973710376501422668944296,3763492480676610673863373525929,28883300214535773545715035251446698,28883389355890008650011861386040235,102285611948,24015403004543045831202720606360494,3723878398533656513547049145263,277153449228916991009379161167478526897,24339961177118137820708011818652595,2416730997464582686614689026996,3842681951956134581177951196085,29856974723800044570495395517993910,24989077562165678022353925388538807,11330139839212626527245479563507487149949719480,4159633292952730481638818845625,2436545287220307378776486646714,279289906678997778231399356,279289906678997778227237821,2218658173474874540779586458558,28337567983399742739392,163513705180270131314024230653755331521,291384330431889826424296386,23041728506159402222755218484007875,17769470778161000238398614088029125,297423793973217209137468358,3921925832277013384419533460424,32173968282603196486601,80427868072397680304756257846635303885,5174273840196140618334971227265175119138001870,61149356139072222536005628373580256209,277153449228916991009307096971806905301,34535493832798366831574,36306615475246240863192,80426732138609165279380033112810230751,658865095573719212305854200108931993080803,305890702469599640033039332,95841588197,3060328028448395935792596390886,37783526057994817868775,2047343430893508856518516177117276456227816,2292346735076584550212145894468149568476137,7553024106797208068991250214271067637046718848810766963692,3050424501049698372588841571310,22717170333585195676965467746669551,470287197976725500236960753,2416730997464618722024078578685,696981374021624002115110838920198848025598,3733781917667456045622029194239]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 96091634649556310168409696633343450507452237213123854797313526561643254856251415957272999634466864581626007913100839271510422935810080435905751788668287577959434525769145871342870179847543088470534282249286936764044912208926534949312235431069861217915838680843325867617780084976665076352227845390475254295780316666164895855975139019696192609011743287097171781375832650402691290161190803370538831101891146431901724326291253078540297962384506186550016163929657445497458128286510003806123158326646509682031999882449794476359057330618201077545298821836582174426152287993223191928171187878087890166836015912753856724110430425385368133797641163699767236462683180882357276007219904026942426672426717684252109559614622889645096989452219096282050083840377488047338156362561437430452165762927897377601120040461736769826450114959044264147681681028361972342435293357199501772850221155052936214042469562027507422826348386010825300488461748658728146126488886917403077778123934901486504511553950172859878320333568914590030794773740582041588622076974004353589094840940488147754883128827816778467371599628096392363042524999588840862002117349863790371954062534398719181334243073883019748758174141283298434952920934879856931513327319588696068122231759146304895124714731664147664002152609307350706883398017661085200194928519793482787474851522255182677069637222801952769853849264929457070191377902730009564376002290509617986975433478695829164386858352085061113224710524274788629613930471265920621596774976213160761207742675879295339611104426433409943377660023069050208363528416834812180442107038910621080106375261881231393772779124566342038566908962007283455309773214767287785928014437207286533005208725823672454617732238596695357343885550486061245816814965962424620791335144394343342186605910230749193613794994995796852011067244078945003413724858787531571798979827588760142229218836033317205325935590852986959539511797742949031754921830555654551769823131658121437026796491045729448381696027629833413625387160697680714040313233919062700896834972422796153786600838764450245222116457057459645915217106317460400975068732212718510343409682557179957036096627205928520435188967159690806931986596072164229503959018440026722591101543305143995941199524650687625706922891587796135902751384348571305121148033420502431820652961537593127712451201839459539607058074106948615909718346889218145409092229061363712960200399109413443915945295806560010942085386797307536626173179250609466085120283221928020965294272413034253743657483594189067237464276476819743102483978826588494998256232411568379987282963422079503622835682899449170846681228238710391547754403897780266935223029315666647295059861705402527674787322574958893272688198578496195354145119297558803915980059023023201066219989672822062027728483404898650663036410401204999739277663429534987340372853362787478966956663364625700285687507637131708675767434372991144644979189482441753208099466646661106116139898659581337121538151566201298050163104311427656914020877386684188768902170481371917800937891696533695550581801650877750843191002480213397623767959759242266754608545406338991125470378786710031224835561586839095363118829452729765964405583398267158141348723933501236822883412484988852856554743593865890470444039088452613080216368803730582816257730135637958339330579456856980619798548795872705815423506020356628419189053800164189093634896615223307228503465304806990227699597727325020061126263044588948360641822109465521295600471819723679587401125373496200948144188831369185590958225357141020306917780184460195145487291911741209000329198471244448567577466188009133794514654950360118243783186851497003482099432547345674478480105771537461581228808531058154797392984171520089398438133482298092101229050172381983324785761408270977513164549362610988112976355550580948998649284094397457484698048799583561854146929493809164231817956967003254438730986723990511567260077354043861314052433198432025551713997142328036313652146483377010769647747866409984716391003809724874624334)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [18662045389798590186104371927847937,295011108088942715088802818,2218658173031756291474678879235,696982703249649489134464017534816590238724,291386101679666081696846855,256320609110236663533704200,2317695794469326204028762199049,295012731672674566862410762,2535592584787124932802786137099,32911838036754411623437,3367337155829644656380692010000,295010370201160965587342353,1328615238961551985241418645183443440243730,85080409585200949090504828480282989595,265995560126495510560412700,1388516896887678726222996641882120607732769,1350403942564537833399225782042702287705122,276876482852898336196400163,164178806342241250217923298087833441317,15578742729772703643040896451089449,1350403944430539332438731522341208832807980,696978714185903634628921937929201616294962,298634195694498312483771444,2436495720228595419067758449717,277154422952952319775224271699652514874,1339506269842911637459223167849955852293182,297428959638095568348845121,309522645611320887280112706,2535592586705766480249178592323,25714123101295973877070237177899863084182332897270429345059929,85080409585228759254296400410623382621,295010370201167567220511838,34978918342278345528416,19797899952564673418709661704131682,276876482834883922386097253,1361289658887129440048280389664088835232873,33208084954392925541483,3763492480381156550297638573164,166173459780896682270957469025534219373,75439314030,34535439789602837730415,7356864646146765486852375785961847528991180199388343571571,2416720116099134423836301366388,285340734711810198651147381,85080734113695610434880810926969328760,259947093583189105867265146,2476177510334664067738701993083,2436561009897618968197820126332,276876482852898333780481149,2931643911904662260353253774462,24015403004543931401038843736167551,362693684952231313743910017,309518217906306064357266563,29856974740725743986936139279144068,502932032605588156948681862,24016026984352613386135953000928391,1611747450475625213286473300916752916550795,2931643918988211984657721595020,1238086335986491268133580739725,28883300220580402643788181124977806,2535573241236033231802486789263,309522350427382521721099408,1361292982525234388692270779564035243086995,34536448719079704204436,229723062631075845329589397,36602375944750834128026,34093618750726335108252,4143813095423579293,461828407020607583086941342,273244834714925284021343391,3050424501049698372593137063073,24988522910625383073479552463049890,31289353326164872172707,2218658173032098639815028774052,24989077562165678022353925388407973,3423140386208715945,309521759915285021760066731,305892768649057679571948717,305892768721132865795921071,3763488853161210035830299432113,257529537037775644066321587,2416735832577565334785567102132,2278081712621519810338830161077,2466267943767591090154230518967,309521759573011450078991544,455773889440793453876876473,10304662541230549831941871387677884,31288920883831541241022,24340010752750362402902629859857600,2535609513438380730910772794561,11419370059878419459031375454875303851738535107,696982703330798934589699265315005591983300,32617663014660034663621,10385792168764824173152388099904712,2535592586410672580881959851209,35273309543754053522634,67798741600669224645452894423341995212,24339485793635942417321298967958733,24339485792427016597706669793252558,1393962083753946957826823672658950916936911,34535439789602838320336,2822654423304230979103673423057,36602664199287515419859,232136189759849295519192276,232139437269527187453940949,295009779797257610433041623,24989127097901136677734560738088152,696981374102832885625458337764288428250331,37634781048553328579804,631635859755516942799583184777927449515231,1901671769201714720458137408737,308303093296051953671116002,2535609513438380704522493203683,2416735833167915194939288622309,20528215254729396253992505972135142,305895130138592277502956775,2535609513438380717724418381032,297423351251352848142472425,28272869506508217428979976880314516224665637908090304637876703962001839344,2535607094700991517154474824945,93547479525076172403227897398994100790558969566453,3050406367162404153156858975481,3050387024349290319090063021306,2535609513438380717715827430651,2307798317750835310067707811068,20771713134087214659384079620969728,6277865081356719887488644578756705666933600516074448622856,3050387024349290319090063152394,11151712112846314364934975364545932863846323469,37635789863667294770450,5174273840196140618334971227265175117527127315,1393964742453297683978362891198342589584697,36306507388855183971643,1393962083753946968701547770598058430043454,170161711725256064938728963765818103104,2476167837747515523384649160001,71514947259853223927910035568457307479085203240961978848646471,297428369414349415783273801,23041728506159402168703226862933323,309521760131563365848552782,166173459731331928607828339608989144406,231612120100754172314741492927920835812849293848250390134419198183059158373787,15118096973511996368802633400890758105718198651627183743100120185245059829039987856838,418008380406042424193099176421964135036879484974105786682697586122,15543226268593178101227388922506599630860950563285725186945424554961452349167636485624,1385323721456598227458197386516551640617507056525709924807160236713815338510056199407632782847]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1474348687383855233036613486821618119701499356396155598145385019435215228514392322807471555348483117736994670056963805366902109952697153340802918947804945482085431048995464792896457522279993206811839862947378509848000435945962326411251756089971369147844170441628511519913683829734929147635845977170614661347002762706325498562160407252088350763398469867219466000112759466360124198804603786759166332172421084019184778587374694618719558696776342677676496921157951100106605771127038711847560303291607317647809792172990752256537170324742957993934782353890936446071368367305340375257384135952654619235129191804922965484117482317015168084341059240101334039181328823748016676291256825294193524355447888097787192486426658522295613066520832507300944586004542532565671143942204439588361645449930893762377227891622775707378280221855023409294276310704815313263016389529421407519432055315541045191625248040523977570217828301990453876898373558446459668897537246424723311622491521540694380006683844748487264091660734572745905123877906708800305791812464464445457498841389353203609363695806323575573302961114208222210909371740323914202259009819321975070811646269192080312221976376507373090221752588682545915851508155969516668306575115832267243179029702659395446904046037588058376672318849490146414384279450318022869651043324278567963088981536268808533989764624436497207315109206329306574263259756455641667160094096558261767097873206862107519886412047527798220362569859174731560243347774636080640217017731630868571091588391344941040021223894196159931559406210108272564528163826129538152240891477095061412683844695953320396356887625709257011755934644563708350634301357045710578700167279283035503902436332411697616984194023682653667592054921993626242032670850046107563685077582660248070990278745322915907955889100389130324047129769768135384039749145698966800835215822375495140350733553266140790478726776946033564312118787782916457291516039434097702972266521462156142172846379165605712302116937797140510178690354328944279976102659808512771156065813751816935227677522838952701167741804224455245013432733887517270217320240913881345035134717282959975905928555817174187263167469282225099035023999242922645147557411525647451234008676800924188242904266785025440827003141297044431673478280281105933798323264359628530767115965254249611102560193989944336804735451272803423166089279417825710282285489056772764098390683194840413699439685324143680380485907611881598738602787715354967092228325484977019797178042479061265554648337276357336820593309655543926031191064689620280518273923333988273324258390031361884215083531897964087931123849439428127436738357028960089911097787286294652007153120372364852729814173240429083101786255442151774517813767648646938172191694022541953258627333317740837952121041575824827845808344993314779971285719262022098272539134473330436817460667292121611363422046225302496177454192750998873600852762739200483976682362391910398226051366720186820314422388276282057766420820748559313240630784168963250671111344795724351378795386243735584811521236953419294858253558877432543839094041747876891099516774468086368537767417517995103113479760299487306273909364087953540355604165132063994926318641668463545075694320944666948658934806399307205491145815485831054183333579358097614198177479274742709941600064190867496076053368447422422150826425710641369944646209391602)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2436557382677474330519436203649,1393946130908379323028887861384174900123270,2436525944407193544708613969907,256314705953921914972575732,2535592584787088910602568505335,297423794045288006176937976,2476149696628070683185024571386,256318840006457571466680315,2476169039441184532649277724669,766340221518588974085070309032566049189478485153716223]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1286755123804164071830782509977534228956777463570682430873906886986643437466593014201218373397273691053754868288449183655385628618824071569223556519073147788331438608463011538598451971646906458440482427249581037435740326548793157295471344080757688940958733346597434760503649227898168131047517994184120160316347429657379262710651981702304405212260616301045374808598102544265478247328544898218098711764928424310837090892130937540290103297011678372271612389809531285880609561511361500489303743010194687438473370958728766614923304731244520253630098394407721948927940683429603653408153678377689221610978847193960239546376008170719115023340097520080986863661430498229695781114276629543309457853124296309960322261154246015015053728670606968342271369481736303949363825077691814698820905124991832472346746975516694970474313572436031865614177486293466190632750407205188568755578837816401995943116592199155926095076730985241774701556105167649999295056418201366601433276813234779721930940870842099042288058011839241618939288169275890955596094446648530072614963778929999944679357631753712230626944738148410394813250263277247049053943091155172178906598541182626226628018808994243001384843716022083091930866779630451865320124554675253920344600401310986111357665643982115758892236075625945147834059374835217776234943867781547195609805313674513221078040302992801473089784806394707776499122421740920792037287073870029612379191213075361225542879237737311646324591963307735424976701313158933564233748852221608710813443377429632157837663967098177815268179516562002435211186221421851693645217867175484857440844992156549033709327366898772285923648040444237615672729792621340369639665816502590573300112228156655117099274431894272705345304851764945550273590270909017530168877796765692123032065208679711716537819080128043626149438691255076125870553413841044153063800218348713737657063031725883894364199324981715804486523287016398995256188521229893776287586225073079606360295145633893436331804513717763670093991138348309636735910091302200018540555604021703520979565394655987868238373499851922397411868529947059405951326639699539638052329797863753625679279558538607732188692732900444920415624599436350853847684484182718291399433392415285821549017465938645590527863140561588731183475310663791956258666977794066719242506397439494744462650065847534985709546096362598590944329337516494283178154259352288365957158104659674518788956279316700246998125342524943588610969613492512082026037859582400265452258478244009285231861400364706954841191928048435680250079268815553044111704868082542856459838557142717290045554730857498167504239802280021499170564345753978862100766056049601243263406854620047884038173483348467385402019199321417124721606034779775513284467486974677460418471402157901764747902925452686799762136244100507631848)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [302264220284781517201020928,2535609513438380704521687898113,93547390322096706697702154881034918080001658066953,10225109599637741990550980380364518357369782053277582628888,2228552017806835285576793921563,2099763938661282206735015778333,305893211515041631793322018,31584627239762734585896,196734912025631659155565027779706820653,2476164203737996141722784831545,2535607094700991528149591103651,93547479530524013749996750303427152500519535122601,2476144861367676229619079420074,6277859094679567251858542991654251931975627126798392662344,4961216046645559013333707061500437705383795203728139156757246922332500,307102579966384845933779288,6106180677236944250947775582964706625815700571740465043942,231612230582628778936216461379148589524884673088164497836504632090248900155903]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16237272472561761319050756642325408131358777506616770050580546719830657736858640880478956390017220308115473902271368189880677519046996684628077388091783153421909253460691142058727955906266140630734333917877177462047364974986623160568855068048958222368509711462940139154004219286497783824712431290780920764308779669969028113026701617078634303140671971196028351939957718913990668713327718274688808000849882374834214395135689100041818243184949678886815549325847036161580132292961764305881124029970089630191422607801675316682513258245116633921705975617977717511937961116338818043355141379383286021037190510602035079482795186719911149828678605595450677757039471440875105222934559728513820341613327925052937998119514693872702818105097587237157136111266748418347518460569118998325716234238425617237901582192871404377631781041587274908863377470310753238312717758046199021455231903028749355071452280393883420210805410994589839008427723819233018018879418341279670066095716494875003592202913455719435313954939536752960403050179371527388013001461135727899849075739963086242844429918270960220466251506999366032703447169293633648381389080140938694477225337044573898597652269658118747406053963540551723924773870587698668185967163245314072825326068486762324440067959628951055920491563395877830823142569687529420951691684396562249647582120000790808114563869165076113567865299168497791427547389724749177052300119162686967022048772470699636248036912309435449347880649998999016823773183552370115449962522107992896086378936041748476800984351708973516453951945453004823794059279521800859665583273460098018758667960163639394116175454901272941016014154328210463696781486197638686400433089373851444659242828192270020625500203944993914041495650915726632894081245780856633590833854415639321976130697772669247095381824469522916992493675680834408465769501831734862445553319277380610138526710709778232601975411215233135034411151915318325290541994969360288328646966163969886973952306629878807937872693026240718365322250833466580878368610297808644987723838803625851617415235019366946309726215048081962503758849858005633861827483154951437179364552381011143873079066248174530707296151948686793700617253826758595169644641319103684463056137212363132208920531903388450046844826219113733084727113086133039065538392015892087079656353398878291794709007844941797849107315937163716799716568998015812689988354452774657939714034006454606604090124375541400712880450190718506073875973486855764334103046847312825643700840253672886338963316219545091312595325095580470415400932176297596051434882247362306997372538277847417605662691857426875963712850016413687477802170069509127651961153031165395920481918922787306453690575934562571249006313540635815901337778102391282832331362697357292206296193735188939224541887506823826876129129583485807075443806991464502938028794300330907792835713227205379462)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2270441056488936182421867496762931493870081,4248872559994999338740375755524,421300193161421285001508127085509627824536013895102291823637207847,302267762492004611255802664,11374665109683054191172298726012641869289233196,295010370201167567222086445,257528356446190115056556846,85080896432399606901774991719746804530,658863766021046400477284489219673850256180,232140323415804269529701173,2505882025615091126907235736375,24015373314535170207209913720806201,2436545286334863663240038783802,162184964348604985494857252019271506747,149555675508627120747522684244203805502,2525695103493445145635467238207,33832128924828120125821589575048000,2535602259293131190783443770177,308312833285020260097530690,2535609513438380711118757665603,1355847134777367443422545915224913008925508,19797899940475415060339222150617929,2377133843234582070754981976907,2047364698541441415172483304642159219186509,4090301392622498481252409875278,279812878904870586479869875017007012698,85080734133492976262689068722957359967,196735561181581219042491285537764318049,1372183347169914212200987860998858359085935,20284826335851861729320266833140592,37634654943364911504241,307095494705136548119059314,3882326258719940343936451812212,32616690140372225661814,5709682301696517132684382637595283649372756860,37192960029470452226942,32174977212080062176127,3050406367162404153155515980672,83084944741267384262372136243547478918,232141061844209301687638919,11374681435924127359361906652910584418088786837,51428270671624536635256768584002436222080022163706609950170089,169495961773748712076977716412692372459,93547479476062880087510271617835126501463681932275,28272963858090815450179851412704244634232721396519703198987576165283044351]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24584848408350824292293609461967588511017326157409670754547406441870415385084841074221919850071607521248580187448215115667851327842039594165638136263173385063655463822004323544620487691849585754885104705764406061658077665847296162571697506221169505870670812438308638703393905007372798635288895145522484378613168346302384610923095977904461603651843286920877483701202223971192649157088901061044798309898468870133872682491647774492130597003469963459928159239093184891086831469342747188570915453359098466282747966882889450307391320840974862698109974639978608754601587714419007512560116081375442729366743458809233384324041073801142053559628317042082652029543012211992073704625570008401199460116794355848639310354847471518817442146996146187680876261884429437387093251256769202921021196603306969778821229591608866759173070201986086093727513737760211477966077509356034563027777109605881150755813075102425318877538079329341788199914511819971841662181757239999786948364275060099056105851107174540788399960216710087459294867544983487211651623606160628445553838967762266032506592265675544174491804152648662879544312148112673549480461836809601572349095181984024326266374169600160151702067871163688329081933141052923129983793013730147388785337842484808855532263168553064117808194874833495228267452934691228492717740748545024526940924626649886995788932110950205693200913056561714197103316014711823104746517310522260680246180968969125643005637866048901265208105764707916210548469436415270718641386500923636896471472305342588369180501669723613208927417597922906255445327349580734236748585339949993552853282451471388480478918501722369910739593290520147677099606819296893982906669367046260356386302692935106688012019047940039199790924952600107087547609227357703876605440424741009372097834656144632394803219970967704689752837842184942531704499154337360791792549448612789081031844328306447183059393298916154905782695255839987016894397485459579863724132410021641518463800886526056293971889679451513073569645210963076046975323672406038475252524303606988631551984286606098660242633607661516764846299260341642374517119044717004707095820190008783789200733248413446290240634803200223552998254170513032879829269834561036538466890458672604589739080414090410686473937663936454909572234013274178039052479950227888672678566875127247055402161936196215642107281617199216100760960262302156960162120699287568789579559114924844048413839401864603620070407077619663347979426811727751417526009863082851148248969348985684416537713809435731416515616339360600262038097978510979382966412873681374669555870805302371296341184766827442539135137922220681453158371828094492863363737732070732821101911945766284433872614634243750864407901684425641529655626176362628397620088472720182544761784224087154676042590604111023825426464657816372482389309512189487843755621383524055362594305964082198847658835154390627600580794373428044711930731331405180735297766125744683762584)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [304682366567314857698270318,290177470341320526220237978,1388511583789115419097755909067700927732897,6277865060162269746390657072063468403121219965305075178716,6277865060162269746390655855118892184020994528469998017839,11419233930313948208430448577979228245008063793,309522350157142350796528946,11062509097488693951017125307846814380531064117,6277865080623426484386184038282251669492748444695356415356,6277865082450303531049812686036857710388102219265272094150,549957454300375629180087241001059392036295,1393966071681135006523692508313782210829780,2582563900705668438134211202602636373569033728873143835473941737927239978241531803883326449874897962470082836958945254911]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6306553613646252290231692964912438394355562284835839749614613746588462525020494214848681663137066356144249793300986613211015431382504864162349848308984065736248155759666276407359245884855912620671547639645812512245915265572483555942984659932662368249332160981002448874726923502013300225734721030822082155294161169692977796851170568397417423706267897476563797572940174381681424873579114664563409985611192051126174196903138943861868777773389891836392493293662695174211429238023100432440099421382489902957983529106542848056504416888015530961312394594183776135762852995726774177725638723405457171617929025987137253916375091787988016403731714621971131296872476837012566744906868048510627672406650816769758450442823131025450749846939353641868237357494918995818669597544337037548136684514840528218285694410976785836452237824031119669205824834450243058888893148465741253946451982012829313862505476017387281175109626053830708259276354749555497078853380886247475581713764947504774480490911019372822531007054847481368501698623562093975155525276266757215424111847730979493677524510430497598299873899345561138662066195649313980560353600677877148890501579853729552417198967761539136608023050040817148327802356727107503226848708950744588873646301512661104043595562236461817731440006703605043422631285449132946603604536291100472986771545545390679324229515398339556964622813058707821236151045671637156393840463021412600854532702109988950163835700860197972237214181057172929746234225762024273760023959218849839430544298992280892390428062824658531922332845543901584418771668403844960722232664167053561875562516640437086484152085361709147395924147058895045170419929949528035273351066833707671806935751649653391285950804199340482842539198750169782840965590431124143703924857237843316637267712995298657689036283515280011289748115168076403716833901767532005447610843469734839218920290883141220061399967179239506094389672574975845232914198700690020529479390004954473718418230609491059634297189887260233637438718996910036548370295934710522485216582062806423969860705269349040831139428350811308190425503995207479448306774162647041205437982706079099685637089526236817802613798422542766601163140504718492792795981389307767324879856148979777439142544356787847335835164065431648815709153986877307670166514069794337820405084751055254132094467713229796763440468557207906376986949854706034822236440838358575171921467863791518372116049949780393078601984449710969592188508616782095030725608426820883154850642216992975461555389835285127489629472015790374412665244533143749441296566774093433703922495508922498580176222504108663184529189296526675071067545855216558470469329761146542627126421975819108646940138573988591030506309960572397450104605042872996180620067691738399007948644518531173336)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [69124724113781719544478051191858273833,33945143977044304174642,11419370059213156097181579632702400077412441742,766340952269140856166859102518697860161175932659212025,170161873895341973220460052578425642758,766340951867727442593307885971054931253505425551564554,90623093402722354096371069160214093808189454589851,304685908918776304995671978,15543241090885999305272320743255265356009068695924248996057252527594827612354651365302,28272990826267817872270156959807023671132182325721049014573717029802385407]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11861792936742092787756655934825761086080117559947095660478852354689377463844265758534851463983717377290480472845288630108263488913843602911476772918351987417623073892773996637143121772096452522444573294477467493747073133789302349757332111747884516434287772201989976794840321070330386977314335278274762430674457505332273256643721086601657737688530225895774860010163229250895779457924475507597539199945561558754983678800159403836715358662675555613362354287507093051064162136862505025877856141398024944033911915770451536416227068125623951635893942597497809831008458277532122322198680480980927991619641778920906165491190394295683683181571912322657938537411295249947465841318304933511998058772393770377641090774937864424724315671809227122797435253285997281486448852119671483592323316021251301024506235794562223576921893543920618321198892390164862664013111452009379943522890148147005036370167569504297691630446457492312951069877202791608441232296473834628190212070847812028089850327387678059790202904396400089633544534052933117237256671751403252025301813387273934784255781878472875020634360015387737606371664308124828529108091637897339326488965964781469613793947045211998593109558211573460258618003497706606170478488368212854935575405533010653932534653062672710522463423860856444645508685866401798285686387996154692093076794009520986143790517212798918848992603205324405750189916052221519860369957469453301904891915341428720590337358075222102110440215038025847353239877825398410664496965199270151685019675049546366076024428715014979985441043136942899930553994074574766032774838744600406974131171675762336190280593516528557673832832044613712408776850162190582079712098900353293964950393087786707081289778153028644335349722289065297743703189897602373187940249981877745611619183432423454801033235839283312587866113207750195934909738843529266400511870672996625713714462037431073511889598767460469152787792844257612669133903894565414515840587974240390324535563483922623226342158882953952996021244412496821685728068782912973253735897798582791884307660954797509956300125853305246452514197584418235693644110316118882702584356696156911772511993910497722486608509010512500827377850988423691210344297501157514891772484014748854901363772703219129687285479491087849823268187159631284213789413355075989939676961403752658781227189319380215992224936143418231007888585041896814230967534471089295087935426664688253519361908289094832674680572969713738623387068724792443465774336456862753228553030502477393427626094243424153453766961593449570080455144121798151692563149991627265038065049359089127049557816569931627537419066248123736012892908903991522585930054386969280022094858266332920502379088703533520581466460779746967712651573143974354737240975536125875077634643385206199937223833597568005835204)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4017553956854800427,93547479214702095782617563180066694341623622312144,307104351286161486278303955,680645826161727554313344410589044968661206,4594082886394814679,3927605124642087128,281713661888850952840028378,37783417916627104866523,37783417958408547639516,2525689065948707464516047216862,2387032527107716926675613655265,19960278086147424687383575307231458,276876482798848542256013539,295004614078322860752019684,20041358196074371364461795717685477,151133585935835589569192166,372357417537512892522471655,2535609513881102575493447622888,272040041236183747312165097,309522645611327484350406890,309522645611279105838260459,279289021235282238562312429,264782796915679820830974190,3525804362961725590651708678383,2169124850849731419436969730288,2268179400643084937144448983281,1257893376615922043660958736630,170161387157184804940586969613832560887,2535609513437822187798076268792,3050430545678742395942117089529,132938378350957311183242123299696681212,3783298311641415384663353434365,2268167311384726566704895467774,10304702164988674459868046803378432,10385792185696870026159227760058625,33832327020622881016240913838645506,10385792185693475230774514389131524,33832128924828120053757393903427845,10385831800987052239343518724792582,20284846158609854566378692655390983,34156845569442210263649387090321672,10304702164991035931339861804753161,10385792185695836269885367168311563,19960169089388443691848181800870156,85080409535713575534448336886492700941,84415795567515960144007297550290395406,80427868112026271033429461185101340943,169496691514600756586147933799960256784,249922448552422045979533735536020300049,3138931042638668686165800436755354380098185255366554755348,658865096222756300276205136945853451870487,279812960034517467256709745548062236957,23041728506159402204740819974922526,1198451699891823006217954697505,276871612173769171545465122,2505877188731221047675273093415,10884048715314325628384766451984207245547151656,29856974723800044516414816594993449,2228535090779325331316591239467,2228535088418015971499210842413,2416735833167915199338140573998,2505892904176598281485359751472,2535607094701207700931704889650,308312981777799533271425331,2525699945690716108436011983156,10385792179645156549684050672263477,284121477454383237738668343,696982703574088819461061451322748981092664,84415795537755828520043395090938601786,2268180609716298340578940166459,2139382856949714265776266060093,37340497948865331536190,309521759915322405422932287,430393531643407235837731137,19797890041790804217986280237179204,2476177510334213606610425717062,34536502762275232358727,1938418523693103515270380496212275793895758,10884016039567200543710345540374194136205500751,1328615239042711351141929650579851876245841,2525695107773648283055474549075,2525695110135119790055116448084,308311653576219420471173462,37340209683300512244056,2535609513438380704520614158681,696978714916476429529413804364936370364763,11374665109683054191172298726102713861836644700,285340734711847580704874845,1101550599175946048341196394358428996023211274939146592,3050356800170584100455439966561,3763488851832612035582506213731,61151628056158386069895997406646706532,309522645611292308568744293,232140322929415510847562086,15578683297769009288208008463950184,2436525943521749829174854394217,276871169560024181851693418,24339485790008722218605243905122667,165508034357877941549763662685065453933,3367308141019678070733075489136,142243623378374542994087395796564582771,631635859755516942799583328910709858902388,37634727007558166061429,299841940706251253621760375,3819448340680712569,290175847027696876595224955,163512407106055497606972960848680132988,308312981777786339131892093,291385954105731089848115584,2535609513438380717723344642433,170161387157173929478655296354956353923,165508845664166816709109368794273292677,85080896283817784868445319669868372359,2535609513438434796092506743177,3050424501049698372592063324561,1339504275514120314093336072836346551312787,309522350535468914121023894,3763488853161210035821708485015,279812878904908069673603906664735580568,3060318349957226315183655625113,1393966071680808192771763265145388060909978,165507790830268679532511307703632535966,28558900518836120726630940724339104,85080896392761338715544414417597964708,3486193907448908450652113346982,253902021709162212166836647,3050406367162404153156858847656,19797969280835569518415182232166825,29856974723799454220641849069543857,3723878398533872686337485447603,3050387024349236269293706846645,33183923690242615170442493933330872,1812555803146926324958976582073,3783299521305122741461758976443,3050356800613450073412544405948,295010370147117773816504766,3723878398533530359980925166015,295012731672674566859301312,84415795567535306647334745246839349699,34481265074602114824066930897625540,1339503611224640976504080513083081382502854,2436495720228649482054496199111,1045415228786829455761797949068030960083400,3892315606715947087957032313289,3922026173857911161597739409866,4011157856686458541390476353995,3852701531657929866203388453324,3931929687973079256753804288461,32129238419872409224308235301200334,1045417887567339584087673761923824240173519,10225384971026902911956422817938016696509724255459987300816,1045417888541014099398050326985730058035665,8564166793420803048093654938728425091928105426,84415795567524424396280674721834377683,295009779797226828402893269,8564177683784798918624673400602329491743908311,3723877189607782855722345996760,290170533230531735378207193,3525799527258447132141183705562,2208736510122649265711853347292,32911838045551578391006,30505942512520507732433790361706975,5709682301696517112872505862614483629014393320,297423351251339651318587881,3723877189608089100496201884138,10304662521891426120983331533136363,297429254335577019732664812,2466273990020326920764349260269,2416724952245188803124070228462,20771693327045110696104533168234992,1822468994720084232015351914994,10385792160306032874743317551555060,309522645683327902709424629,32210368003878269464707326762230263,2535609513881012426525422100984,162184315222353895374032518914072781305,305894244460641159907746298,170161711735153546822488335722701922812,302264220284781517737894397,309522350427382523064328703]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 102284080165072864344510341018770620745400355619672894756060782632694394518136537863774823971684350603579494792026617965257425320598822322045965018289240688547038650532368723017138121679993314301618405963902040122110046316098776081893783474429597461433164024755183470490760504641707892360371920363494136427123210036940643960733014781027167569076072174307998800847211236468733681052878046739638809775513513273371557138984477934959427633893476747463151627512012259132470207724602577259620002229183478781899537293963651417818636348109457199519177663798683594186947140582109124242800083272885425993104668498577508417901091096347120203709209090955021830522740633437942751247689934358890209795588463410048549942023161861659472641557623259663067104541607606046313979594441659289801050220069893517203234989653262421369179545149616975014968930916544008606149092620241319075276256689908982000423600186542523920706737213516608994774785326055843652173405530161945595289112809498494314600775748359036555117847876073829448100664259924762906109060952768159172070344160371476485786485062852066899695502358868222297310911576841623907966478508931188383163496732179916018325990387153157507607196906684743658206619717661510405422107513873458682803113767756812035238384211873017546287307226146586187283611645299178324379557776336901152451230396683153144386275523724944182971835000390860519605765007665468928808225384648263962630598936752669162695521366836347576713096070298135066432724335629226917764867768912802465004260012333622903683617422657195121168668856824535473738805693598790739859695478115519881897944819009723172020037493329219825542372303981344093793095427562300458301667909542464120107263135862919949285091491223823974263334682260280105819281731985878650138617948575575573545384572388464810136999393667084348853059620136953395771520042603491326141789786148762115310721504230639393916340656778869769467753656543497989472006728728267157232351842876768963437508640998691144529248697125746530139419688796238128124180012631015152072243305110064747892295894260253051485787196978237618111499766003022545903093735339109951910077066037626313773777527437753288116738668415644133427897363614524791993395271622965521342491067465052312887794826873531581658354284584056221279035905674805616483152877010866762141083213989405077546027691101330633733295090529797619160023765825682934036940040286565589390780851054074606247672401460075182302284688283106176209274174981506486393222194738703690240407128118499661076866125614660339146049008282062870920036057370700698393596111975608180799942212633737084902712170696503862545517113373675783333035678608319469112737312294384989474182119704373182071835923152329558827215902665970381199876168225476717849363017625594654481364387233755451014087770785592931450908233183958243483109082040674067218935069755951407654157204082825234684086455443177383119704454229699818259488448646111891415723417680952648098474070049831876416144079966861986226187880259885054459449967699460004128011421803762440770059714175138195555921597639431794511950496085473652295168711356898104686575912530455714304836585806995175647262811912538394718145720557421241174197196606689805434634679479025296448288364246968182402929343054172307600344491489567597118080177674764246345969274853069399151246649317660359201862421334645922154087210510899028443164299981682741950736064642641210270188795634674279504366404358189704038267256106166768164207531734617300063855177226076893839467142867321126230692066480961011933607762094021644709020184532899599278135843512930681039242408858502736)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309522645611279106643567105,31436620943808122167811,2278081712621898198469436252679,9024387426292149115675112204876121785485342576423749034506,308312833789489389597860373,37635645818847963882006,3763492480381408787072150282775,3773381491076774974134491947547,299841940706057737695699492,299841940201654579430203942,85080734143402544896157597950016791079,3525793483219698919139366249002,31436548934595548848691,1252388663997292364165018034930467882410549,33945143970446965908022,160191122354913103394714178018261082692,10750244244124115613556375569443665707565851206,257528799204034895367742025,302259054529800367040471628,297423793973223808626893390,1350403942564537838235371818403174439133776,15578495133300447116104865083826769,10304702164988673883365509836874322,37783526016212301488724,2535602251323164881062425797205,31436512846421143691863,309522645737428272843039321,33208012896797813875290,34831578539479455081051,264782354121709476276445788,309522645052762382226629213,272037974948632716422619742,372356974671531139325010527,272037974534283957713117792,305891440447448977056440930,20771653705709708188312414103544419,17363723556930486205332934054912613,454574852247034997724979814,2931588309728621241824291496552,2535607094258377719380438393449,162184477422205975481192584299027636842,3723877190198438989235613901419,10385792179652536075982462998848108,10304662521891426120934952484348525,10304662541229516724192953669788270,10385851610444499300870662751724143,85080409446521439331226377345578443376,85080896432375420562882314982115385969,236623354943004590835308113878462898802,71786750255154611560057517348058440307,84415795567515961472821514555293180532,20771653702081897117254876334662261,2466261898843615327814699459191,18256159483010440717150310149137017,1372183347169716012426652651279290286776955,9817854989305323991041999526208125,10385792179651207171816620146729599,574732235899089218399341622691308926377406235463066242,309522645611285702908027523,301058835699517911549026948,2476177510334555939558418129541,2060145019782139935793348878982,309522645665335493895430791,270827720116710870238634633,1350391974319635105628897405015224504066699,29856974740725743986942751649833612,696982703330828668123036808334367241249422,304684728327155587584369295,4129870738606087869005743170195,85080409486188720408187519901994623637,1393966071762314178257234696002224296829590,307102579389785553017774743,1285060426521840917223159052494453521687197,706470171562447216413640861789610167044150202883646113,286547594045691218167341730,180784176036588914836150370941794525860,2535573241235889101223127458470,167502200929530090801243688399400018600,166173459780896683451999504693614682793,309521760131525973862294187,92815524155766011252737735356400508105372667388605,232135009168202183385457456,3367308141019678094922330579764,307102579389785554091516725,81756933848534357692519516704634184576,232135009168210984311366529,1851340784626054464984206805778353072546690,2525695110135119783458046681989,290170532059437488628081542,11151668551385787325888787545494461447919379339,2416730996874286876269943759758,2416739461273719729719708132239,295005499576081594338943888,221259253295808386007868307,299849024472097771527086999,309522645683363088960824217,290175256731939309749281690,11419027014706078828020574846152205135942427550,92815345869615722666225907009190956585825083597727,37634672962157171811233,222469359995293901565764514,10750233357081648259455458907449263346312815525,299849024472097779043279782,309522645340992756230628264,2535573241531181121590555878313,307100218206544119268909998,20690494353107233696700559842616239,302263925118853128750179248,307100218206544118195168178,4558181610442859444,276876482852898320895091637,2535609513290716609567498675126,3723878398533872699523302990776,10385792179644418643874712011056057,10142324016896008946254645647942597,10304702164991035066639934303806406,81121905392604040662918793280667110221602214650823,10304702164989264179208858186851272,24340010744287881575528233358894026,232139436386788674066752459,29856974723799011120373950611497932,3763492480381246631096749007821,156867484299498982837296319194938221519,167502525319324692124102191981284434898,1350403942564537838235371818387785034736595,30506011848043778176238358417941460,276877220794718876200477653,297423793991242609478181846,2525699947904433569438148830167,3723878398533656513543022617560,2436495720228595432262971630555,11374637887092645672324998302598334830964909029,3723878398533818643129607955430,37783526051396674102248,31731822944967077962730,51227280879324157705025302734867761275501547437283718903899116,1393966067056369278283170469682144677471213,169492148205331934383650076477307757554,85080734143383199721626390246577939444,696981374102832860234769138515367879943158,276871612317917347922945016,763343776894507161517650187876001241857985177112814591]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 62218310575697818944122435038834742181205447930462137673995717738180794704521460317038243896037749879623132024588892096234334781690485344328306335221192309610383490303872329609003254678219473602655117442767317477004273045589573792071772817898795792946934301944444246073211109385641354435628628193649120778103063027133079878544491614551865746489992925553815078957976981109628684676218821278057301927792878786189658790236756470644288929802254436313963233352252104064944685957719257333130356131440394241710772334301881131681450838899182787415136168005450644199494663823156406795710231087982704192766789643133882507374062905614224896023164356570711424261547361917429856287577327939697891453125696876040644498069133163876702296835887140548340718308431944728911110842391233028150207191178963256487903180787865671258682364326079387154017041466333619736323838351657972539515720544049883704072439091889558286489662999791752853266970633740033401581874474725959482908033715563526865514811357016701427645146663258966259715826868170521294825873233201231942766963756646606763640556789208923985960784327482859451708641828176559517324054248108280647523332021442221537220101000628951160063289323868673337522667917609317153433333051625927978983806521763845971659581676838209257453262662294190325615757680957300905768307173982395978978908105947423576170435634289266962963777830136159339741982176612508008594835327833073821443587992008849064550187357020167343697000294573389937791394417870404230854157376351792347418837091322165874135637500142477397762566127529991415983385071657485097358727514278595782200465806438081921183056620741730151927274294464395961879267860540484608977413395732864237406969029582599897981183413945883585772951504980543027905184179223815119255868947792577912725800016390065438789963490311895637829274534302946148924593174820026052404642459006733466593996567699358372218446928116772644918518207837434471145269321597972022446752425670269801800005682126292042519955867057652860549705462473765948427797230333150559494516009205060593673533771944164743235157865514536403937778997130988176542607122829393758740244577178712004393904213199127181985436684569788806512105347990444378398092520699577214534394257881242441294392625597894766662803389703770660379268684857828160884266370816302883529504605404890567117901288522207000534964520778759815755673608322958415171501596246222725324637034666175118604964577739093550488579632461041473544256353529673167850416738571657736981426205304234256268825100156075222353299078731085252564212073826415700914402161143564868961174863138086781712463242661498499338360799170369388890135171817618324926574004061354549913324494848149648177049166630506207394971893587583159113958586284308148115720055085547895128597834925744187955854609672902126337199750113657463974084800383058167045444813649806494061220741355925158586445952385007652501735815861713574782941381932183569295852844443930126959774435217018207279965304940188264633397479704259332484433831606839728488547564633501882682606192682801408366110316427607084956740943411546602568037852728463064091538295507119269751679187877373223900636677284337276273686268144745202610203446794191307731782704693102676627346840532563482022784349794514173387327757317261532668998479565235401840020920656564059257753076555673777207899604189900203182336704672552695352307150500332552853839408489391201197437375566876877666441857977044155481933937129654682149084022792504526611865274696166064308812508778555530720556495850899971613033634)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1350402616338675437877422097699664854393860,19797969280834093634738913020617742,3525789855851890149130914538535,559510118846901304955392687907894054144892947968871321131628504109,232137075798055372184134702,282920816586847323932337219,11240904201946077245576854656297719891614704709,6277865060162269746390657640159140465459638037844105012428,766340949726839568651203325214738381970829256998954282,85080409535653122159773757138315388203,2387034944959824541289252136236,93547479481510056414256667532400682546778789553661,309522645611285702908814847]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2179336081180910627195998162620414897676335488580183012705088504272204191863657083839589851624333581558997468540774321634718624017174437615021050921063932611154714957577662298111374992721729386220905103164373211376238888558723814952318877265196947527645033810324187903407665204200394263190981258252422449164303561990065101145455575776426578822627617029973583095430393569781529213570324550126612790463027296704394896624526283845235186913208022140421093430155319309460328313641248219477100374794081650326356609921826848597243210283965616618841992549018349912664570708267696051617419904900564154805391569522646745019606107223862478625938155495910588044858838670489148173637220065216713397652344912157794561341865170061823156312610313342972622409583823139570658092866220991298409246018568559100667705251735640105629109856618768126584682534343266953087530159729353124415828855860758548247050547792706704530368067354816920734721583262184523988446848463795422156879776703133024835774343873099031165118322047211974746367048449750924292772678799109834170180801584791139639862042828923959977136298870640025901406981842356900215095553382797282161635652425484243738801377628500936100830083709807334659710203628378304287879687808629847903211185379704860930414019252276604459133472377359010377150801314952539317987809646499783411256294340531659506033635777914246429394640745969342864806347573168616706011809372711957270676112310889852162913655968514932275788382141768187613848321679667680974717256376181054520206492171343636128949076241455418503022932679451744638843855302435585934749732282989659000596256965153562556171733301133271782130153077780004456491909698122824413239842076270670194554603767058759009624038555317204617618689731698101491932975087398015335049489781662772813806288682821312828630069973770296982504302442238683317882748799201138116904330681826513280493718352570648281956290411241745455205178109027038639227811214054212645571643380438174764439235290695448782501862912465842226593435422735140763364932122791397641629108895475130257102131900648395492869981767775689794809761043260395951443062118975859030746621310211908215252031348901188757470038233352962604109858561589084837870102741712111105081624969665687149688984099188852955938781402140108751823698234414168536564712032828486361305636845289149866129857921974011020724463123757431855050592287908577574947539080429173368682542992596457747023904425925792800201960137357711308661599413163408224561314647579527324842677839632811910928757132422698671727218843147794227067938942711722845344769196526252087496028363449552945840340822888123965959806610356977322409258836626246242592648437921778936822502451123443314188655564651565388631403518852679412561753556443376963825683616616194614297280586688968762106617924368413630294325421346092499575177548628619646055026985171740445268860606288794506856854957448220979608961664)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [33945342142024709744162,32026880723170248697403,31140950614475461436988,20690147664607154918396022307563070,34535710009978527065778,232135009168210983774365363,11419370053895270558380940860888748571932141237,20284846164661863190820631143327414,309522645521136743473456823,1393966071032078092166210362582073963587282,19797890041791246993900453969012435,1339506269924288866299686228874358343870164,2208752234275538216257379641045,1393966067056398993680259463266605144745689,2535592584787088871020418606810,279289906697023172663289564,3723878399419406447471489754856,291385954213817473924835050,37783526022810445784812,2505867516734332337680407635693,20771653642838923983805648532940526,37783417923224175552240,226096285172231957805475569,295012731564574960190138099,85080734143383199721572292067951683316,2292222449743672630152914331697530260072183,33502710378242754946808,276871021986040802896422651,696981374102832860234769138482382531110652,85080409535713575534448354480558089981,304677644146900954252748542,30107896884559181424383,290170534095339431124182784,275659882268902548737271553,217631442927400348351375106,34535439787401395218179,232139881090491989481662212,475136182460442759760324361,479971885738901276459149066,304677644146900954252748555,70157743640025539355388381676185171676929472112396,2099763938070932333387689928462,1248215938846057484369680519767824303773159699152774927,11151712112846314364934975364545932863573763856,4050771934844069234673156007700,3931929687973421565516031108885,706470171562447216413640861789610166972085984663349014,34978161645170424456983,2466273990020272877568820815641,24339485793635942417332294083847963,15577900838654786720336648629004060,493270070439323704448001821,473927257325489637652703006,470300479866645750128584479,478762960676014545556219680,489643293052546208128575265,470300479938712141333276450,3922026174300831204135430170403,15577940457572337426774320805455652,15577940472081513693895267054528293,127616029879760787607634872989960808230,3882412094814658515212719925031,127616192158830149749253019072460203817,34535439787402737395500,304677641894839427003230011,766340949726839568651203325195395568856995190203656042,152215023827184312238058231641702213483,1383075042016412920180415109650096919062384,6277844119766943884576531161282005134539024994521976842146,141578360293848703856863512767005468580,51428197013063352199767066186228271510702948242297989618378665,28272977364397846446461336053715220044075917451282153302025281052477401087]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 26509201501696973407545846776763066263381410176808162395386163020812563681650573160357611749163274930408991091928557457817546889864810946673759609783128121227070964918521973751831654228578433055363714573600422436315877785080670516607601525133306889318149893361195884653252363755399167093976344062802961787288788244071739855469590776561342323923761594209951681131548104648302657350535476950101840756256213205726596281605942005753196463468104405036595750252515921717758580948349328134862772897270588261490060857258174443198843112600381204572170670137081863755409490417462166389465168225857472286456398364316869325146671818250711628658949972890976513316164065141738294883356686156429586061246548569033576750720190846793766775120460362578840092090609158952846325000917399379908599158332250533577200304303891991135654627589617535418886771186606328414717238915834875069705373833966945689387996913672507293581458048255626991496880182462115669711861702008276366559930072545441381696626383829638235801444403827215129896297939865097589816859457690199828051245717113465030049649052132335150948984813309527883382708050739838822551524356443525702126058494173577050115596438329539388563871491835940736175808877684336922713230783197353715063414086121868129110608286602616291991248605325577896841099383304779036861635436104886632720808542642680239201374909488887797196385519997048149150809833882073386326908615896375425581125959073824098114394978521604389485876157894784778051144098224659726305425110344226385563816232639585774001018269574872675624851631875368748386571805421962625147048275870851759141186528301384623284696234328330801375392436012494547748519358315467308281168326911242111614971103548919829898990133212977314771198806657661374956900741389661267289101376418724096114307918800896148407853331739875472985937493850248170369849475874366902682121772508633682698274821291829903095964318756307809901923580974096710513805541414690845612866253782273936496321265110877725594687355387949616798899189059344162867713708251363975872824917547262828614292877434903902829233677103187442257171332078774652154646326331623533699364229746527932466417483910190738956516366964253441412688405124424273195231535483125686954783730470343332297093496721673084042206337736332808929294074321102682935976519593003702868767905951251895833638858231429732397461967714269175812785511075208480708283373318150297914176353410492135846405415292106756187628479232335412926049171391133448451139598157778664450214910396231156811074764497307073685316125380109217459886640766326996051218317951464969381935463631941198815642584489339094262639933926377854827307327487940581997295588806184872763655443809414691297676654020745021701693526825708526545775036679095678313050263367947168363770009296113498392604914032048374429741565311118572145531222878258447233224418770924744784698221701787673982442781360632816668652052400850752609476635149377415979311152580347678669886635344382429866403326886193838319242839785401787614201387817347265131150124260172287464341856265723440831289470399754878212103235578379830146415338022634419246373646017086693507249638249410752686326586320499550120015484428970066360778113716)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93544669304472197759362541449156118380543094990939,127614163769315770942289491918337091678,3922026174891271129682211678313,441286260267961041140328555,18256070345282983071697371538663534,85080409535653122159773765935213783151,2971342618559409222554455779440,295012731564574978445977713,37340443892466804992115,19797969280835569518415182232725620,20771653682734213864760981151819893,2535592586705766480248910162038,270827720638989863851305089,170161387127415005894634888052086941836,24339961197672090489566135589972109,24339891873029890508270741239015566,1045417888541123042958391472658743220512911,19797889998264751588655474400471184,2436561008569273250905637693586,33945864616762796943510,299841939787431176589813911,270827720116697672877877400,302267762221753456221333658,276876482852898336198142107,301058836402119036642306204,280504588657459513487665309,309522350535453520957974686,2337507670063300966395765467295,3723878399419406489252126828704,10385792173607021534202577307347105,34156647478486546852598143961933986,9980015230933755707253020429002915,8564177690432805097093308310045166716279105701,421298987786077979595935639529295595023219691201764467971671894183,279812310759717196690323006113727817896,156867727846904408840717657774124083370,11329998260472631148445881274816175637263263920,6964234462256231617932774456098832233233123661573324417204,9168609846400750492813478274312376,1328619227943772031500840053561825533798590,10304662521891426229021343541242049,1393962082374228063686791471870731087784136,84415876746694950044855696171990296777,1045431845759607247799017204212148028287178,309521759861331986184186059,3783299521305122719464814520525,10304583298566385860388154718005459,156867484329234935945426469988495010007,33945864616762796943578,270827720044578493034309851,309520579377813059704039645,276872350151616307126085858,3723869935610197326985517902051,2535573241531181121590287444197,36750364191117461694695,36454369591613561252073,298638475717465376836856043,305893801954967178574833904,164176939994121418006511519848099490042,2327559415213290843119338662139,1344948128933344516610576950574570678954237,34536232493511633545470,2278081712621916259063003359490,127614163670260012812817677186920229125,301058098604442271745059079,305893211515041631793326344,86239034614556544972368269261427022335432602331402,309522645683363088961087755,23041659202071155018391145358698765,85080896392775852466333774888106895633,18599866909474991029049165251107738741554194711,20771653705707346554660436861528344,2505873561363520493809108527385,2317700629729882789383269001498,2505873561068372577634639423772,2466254644403037800105506777373,3644650234838872560057064106272,301056475002731210129549602,1339493639824192166734984476549376546711843,272037975092747905303882022,18580588895314337353836856132774183,70159126324348779324917061170803514358843705174313,162184964378319172772299240758690457898,162185370066125327062785836501350492462,301056917940763960295827760,2466258271770792452152713292081,20528155833606477321852210735229234,301056475002685020172200243,277154422952948692408208216586257213750,170161711646008562710493877278934575418,2535607094258197599580035000635,2387037363106611702120870586685,138255939232536870584416698647663913292,32174923050122514114897,2466258271770720390160628853077,304677643984516255468398934,1393962083753946955408824675698279085779287,270832296386564773354940760,93547211605759713415139864751447422561285550549342,307103760846235939496798559,93546810192346139863923317108518514890778442901857,307103760558005563345086835,6277859080793829831696979082634835365273043965198403021278,20771693316163154627787617409706465,307604102023312142793877638547812800076712008328503940661775694224019170142712,842241364261086230957187987228429354216378311806681217729777361773419282555802256551106019182903523158527]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 337088720182298212188225874408220963558663361241931477780461386543023339338877233218060367229073748440645315205931648886221330132113173740846072126334057123311933459967762982104814003254554449765799170713033996383516535410719748624083824624945632719351226619939894122442875825687703892693281649362822954971340901098117599215061454934077290701253258755932920052564360364539555656157968241673883828050780092675681792510701999756075783119587636468229099133598345261980558726792263315386022188537234853114145216859986323740415280464459084423019788038586094417748713637575028838979682857517291775207514241984013058097283299687521342084937255198431738103887919469277945436541757730483698260730500819745301087372524959862394147991966898304586941186954313263858233013312360706829203836315875527244609066693638414146469291934408040938917774498471650302525865822520682903260585428768032772167939076598350506301248044181117758397967171557451653314823378221973077309407236053804542917767332671749060150129665550675215979640316854827566635965736013612323264254381903839168356371002784704927986616737145959843002044590998228028517625390364096591117298517731257338069017021753374286543611839365123232528465093733506188758308577347788090626059315397417470243682137452684811975672946287904691850947532435179535490100889656999134861838455181808404788706307335878216006479496109800547770631812182157696671868958040900447633538380028673447628329310736633305871565151584063651027975173636169609712610417310318731040374582430075464940944347603754464516696967357115986484107197008277318258246196870947537067721147913866786252466860314499646417849233710217946325491260396409419420031667169613780415593967471472660574850654200160304620865232111284627662754738222500035521726303661016573990172717285463288876406859565574356869454021889029374171968506734970343097824180661571467607867837654734780298109594209475371396480989318659447167979577995527800981876197687367658882983631840889883690200703278536039805793343965682347932603917876775092255589892369647406882332104910992918609338696121800477377669351865663586770908694433518054958144825473003355014999583040834148538333870410261748754247596776368102092350082535718494891672928116352940466427737458364532663847306950746186650161756343402312704442999349215083843685128858598790667365304416836291526906317579529497286335722908469439802431763242487303060275268155763865957260067741136564337776849812585505169259508577903836486604854859338732036266628052140598201616781854330624447997838583315899491876960678539755900970769430646712419883489582542853924568508656720527910086106267319802706881775846323093868194267900172938929142701608641056716764974711460452447438866992696244137273278779072255290365596690170295116944778681575856211667194171864401673661815405062534361004018575394497124261220461748199448014352387901496465938614813460825806340683059205433223969405156981959877305300211583673655767829473003889805755945703597893409934456325444713113804983096867637728854502198671586997332016648588939289600288638849963852043784952070309753904489298532888596244455682332164465203574848937777089540118980334960645020643759458349091617442875554073127643441072679451561341188300735355328755285309874421093398321009316032329854454337212171514618962927017314517836)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93545516749124625087781108036858701285811096037942,309522645683349901532932663,297423793991242603572079165,170161873994417072833943271585253173824,2278086547882454810227791374914,19148892559436278196900187464542789,11017815072221958190938535887656943788689369670,278086146560290307428067911,257529536695482281176869449,1143455502731183456435861761287048111644763196685429340,10883961592393515176935653098496457722015263329,30505942512520507390133830403009123,284125167235591924536388196,276876482798848541182437989,2307797108825069738643456797286,2317695794469416295812518914663,152214456147506049216739146477110045300,9655496677275328908412272786713208,162184477570773288781391506868415769211,1339513581002873390441858868240639137426044,170161386642136465275227773209457732222,2069001871613310600236152527481607106996865,2297896008576269410524477958787,3050356800613450082211859147396,170161711576683920953522681025149282953,257529537037775644066327183,85080896432379053391773967959612074649,170161387176978552846058154232874281628,162184964348604982542873693709627173535,165507466361258010414559547928082393768,18778272889674375373541249253842253452978072241,20284826335856732030056890752543410,2169103090184600058136874724019,232139881090491981160164020,2515783127044248857767552494261,2367224277700905151633784056502,2218641246004390540355429214903,20771524945434970303965188069534392,308311358410205264472976057,308311358338147670435048122,305893211514984435713845949,281713514026667976542923454,272039155990699149617015487,272039155828466208938666689,288967659078003538362641090,232139881108455801866955459,20528096412485771998985362654374596,108162540439980582641423834397963369275968168536773,1372183344898086217822926943936617986828998,2327604146206774641489642269383,307100218206544116047686344,170161711586566885986520914227554691785,170161873419966953063036022318579067594,1372183343274710990420703569547681793354443,170161711675719122472751383146485787341,275663423106890615898811086,36602447773617727253199,19148862845247819802993957906950864,232130434375680703805565649,11419370045916900757337125790972510285646441170,170159439808130009804162217988629474003,20771713063960809682045636934904532,93547479383484143617396732944429194509899408616149,766340221518322190715400000676278993262472080193923798,766340221518322190715400000676278993262472080193923799,305893211316826052109544152,20771515041914656020911993760262873,307103759981406268281596634,20771693296818570590451874561796827,170161711487537727472986688580730497756,1393953442635971234255861840186426110520029,162184964348595311136460916043357891294,286549217611371267902941919,86238945395231562683280108851854812062137321958112,170161711487544981027399942411187661538,170161711735163216163099988497472170724,18824344281917986357102609252231909,20771693327044077426245821416876775,124238924613477565415021330500529384516667891952364,281713514260855157166189294,1393964742534457083734110066594524107385588,1393964742534358035231750112671490973379318,1267796896192209237516976696055,1219699619318030950772357344876628433349431,18580846421902980633142356317580088,152214131628957227231124483407156882236,305894244352561382026783549,93547479214702095782617566810828649905432409582399,4278474325141597772667568859968,85080896392741996492780444898810440514,162184964378319172034213272031303052101,166173459632335415518696378212869483335,2367219441554904835348055993173,249919852403992775761147759165726042967,29856974740725743968921741038103390,11151728447729966010721224214453586751895120744,499305107032317927720135578,1355837161997308678239088634889386070125470,10973295252252468825037418166367798193607945121,20771653705709264871911314071497636,93547211605759713415139894978577409646936181353441,20771693301656340156448225863150566,1551764695848003534099956531090337271786474,170159439808148143691330319044497648619,170159926635467216174263571892079176684,11062421990519836482704572960341127273558060014,1339484334579164754339614671350372730153967,8564145013355478223298180257337444841858018288,6964234460794819238041802235358240446922477626059955710963,170161711735140246277289333371252517876,2535609513880904340134365080565,6277865082452221612920924706102013594124361886577676168190,1301378027044901229618190514689816614448127]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1043076665712036151985942688078604799944933105739342133171597776344630246767807236572722261258100681088916540906131170524772056198637940249543536158917238312855819298236809832655645273197912896240721664084443274193534298779547621754280094199470978845229804522192109045157446162959090129206096261916772669155252545579200068610953553808166249947922923528499440006025951476584259487209536430036068820539025927125098850684269804094198908165862649410596820205700840523469606004529978982013101889367655682478627526922306111663926183187681915887424425891943496087392525495561945754670655114646878977044763910951275035547721093184204789780701157262396958281542388895006339991820250623830529731856880102136671200445672435795818181874562999887076242329718499974255964442215272132118522323359278532980927615527713551453019662113881449893039711266757506350481823635222029445075025775146853944636576656233328321729188613212740768841464324659203717501580417745116661354137485878172074332727611221973830419564436678490466211305771524523586337153890956933272119151212838564067378629626377073848527002241491715734495665598384754951684652488516138335374664803851797622084847106658131908250119637590911919393471724018049139521702252119967684608906214522401839367925101265634752129575744432167386766479195524785987576092933715532930932793471959572716921797747693952321963323858742405510198055092647742183933736193837551122870065285863746919714620313775290430039727727139029790832936734532206642458486425293991069124954065961156863312080064779920520799963406861631043290114439252516873226474713568832619724916131277396103058376507865284693341208258909426751766027444458798917136202922148539378864290238649457875578476971376109176344375599699567457622754726696863408183438543085688924679715677034302115579754811489365233400130670425470866110962585958298384089833184455998605041146182963281417023921122728483306207780598779443694387079024292071449300959725493944814104478931240697686124663174552858165548659823802781957704672908513625891198725430524896040554972669733796932374669580420942670496402864796530215543026811541401337166694090354729232215020662376873474643693542536395903761324718997611810532607817921447363817293010316807464245207553948622191744926309342980987613483604277141158609890583143130384750409223687155457558030889171367418096667457812106259639553013265517357999680458897961045011731553801568361488249273229477048513035318552799219466023798726058927138231392743830163398260708539171576496551997786477357139503427190386986132191028853826668461590508375017889461048138222399250168041445328099983439464790051338883157605502337529762461578491426335100861329387686510997828197847029660902851192085005017897429320063992975594765707439558373431978153291068513754474931785664179637655073357215192902341396002696257256925921884951050076989251328059518617562505417940131914831432478278447851078772316792707478573027369794543030449152996654799845142696124117772594178288933823683223233024621150357623014423445662280686589069045162394438020079607912728479639409671316355594391573333567572031810950545748499754525932275912094189833331699162633537961733945104175564669959656333095266970112262370463636994773916862028658248880512300829680653109423379208246142963606855931619477387127186726473780265958671277044260939176487516777949907697434178952061037826678278353658936431763113035750868989)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2416723743319369188481472015375,93547479525041608418806042787925813905270414159019,1350389321056485097616539351563469281209529,2292269639852829002116023942870511641341114,93547479318149929330875457002194052586755341593924,10385792179645156513637660393418053,696978712644440504751394697443645699272024,90623271351307884508756814793722583771283991965076,46773449806560135522693736198310859043419420241307,93547479323594447201610472417608046305663632977384,1361291652891471547695091394976155716038121,766340949726839568651203325191762445718189946593783282,766340949726839568651203077551763547058856235998555635,6277865081356586083012800366786623266492626789218985717239,49419083212777634319016188652059344111500003193485883489660412,162183909574165449117830581109484400126,18580826614863680520848457503256063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1926739433560765226022469952279068338408345119075325425314242293752483750602175656600963170357300053376608374427772103587069337496901557453199740924862780789446006930503116202041503409354415229753941896475833568177035751949137880120708213515539266941786657102868414183185228813188061562330984719235702876163703076088776344973483970249604657804116547348434551065229987822376947810410829358308316184220566201459787575060673047857451136099132776852358027156772172600623648958477008294607313545488935792402020916976688721519484704346354683510710691219238251724402677791738492331222187095004473889381856547403944043901373761497894579252143227428582661605984772628979654629383686644181768250568864566171866885985357183731051700261148555251239229657190726380127259760672126552751739813730273820076336992216546840290909436276776819411631155872682344435806941060312815487975106965682026831916771295604471966861206184209671586401136804190147139382248191158221859249375777241446051090068675956506824390995661498525144179378248857490808258745934942832708771695588809729132774099200552481430759706850309581989945058123221720141616213324354144023833416404175995737890286693178285770123896916848238138723277714261268180276427410309515935303147008896716635764796224571166186424435003965634146997921303624792370998991382256232628576350386171840102616372515968785314516785864564732362307595860335569971942308511069726528092610384935896215611153354404172364461971902846326651487344184877773097842176888241742619547362121027937028450545469201298471627675532052211582666548887571496305930208310834562170727122134587201170874735816670686262342277176916361234853507551156231736738782425178255077346116244463627573289394641170680854462052670776798532886993569990725882282576626753648245566062938310247904889389963674340344353487808092607331076117705276746534178325314869094841134691721977762802325145013009885587863227435048583572915339142062549964327834482330223951089696131496135786343825002826753300714706753930305102598106662094047684329721895477036835069837020366326490330865699012766318935487765454286633704913445062435438107023501586549235542229739085810427745538438760195719010881310857447985583003123160452706390017730016708882720517867959449578379585776328588766990260835935755356424584122101047910957433270017612963576228342093609088349175159191771267845522187299848585662316624103976050281791879669290779039019330243079545803010070121353928056011065528654410079064198795777372213635900382127055480978778176394817070033757501910164845782683297730098674397594464729079748851726854700194969145010759676329560900349893082070840662365772509756086108025166848854943085471462984355013727749141848427194230780168822707261926631597491936918485950001031130592656129249372018459598314013016409470088439155140367190169328392381016593339371167979943409654403416699644263644596238663289096)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11419370021325939426589058004208257463491669641,232139437827973541248020106,11419359154224650595231343345338743225113915019,18662085013552287127045514213731980,11419027014706078828016957218404522597922287248,2416744297862550051749718404757,20203548139802003224431331486215833,165507466064124594363943468190943686298,10348792708290509262703721594113902437301923484,1377626535569432921160978983993820818976418,3451289524619432047364309916095594117473387434250379641074505195761337,1350368046998528688624017143222959563255483,618761141774405239079106001179162865122993056984344173414287421126,18580846423115005920092534415044295,84415795379304339637605097185131409112,421287737822117265058583859663696546276867503689446196683375161052,3451189148238784635365765564940631777075653886687631310521869712404312,51428221532992006053988785298028937485938269897203445843013508,20041358196077470579637541043974047,573443834146398990924932415489707517807720220611663215623162652744422384443320972572204616798113190817776,60266307216629760077536192422416198311032371844147839497056244,127330109325486009552597171700079847918477722330348042038251589267004565569988654053371903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 975349163567993633009248665666705618452451559530393869411853533457273394432198072153503966807488914326877535480776472209120953579160848871055721539819471732518272219628262774891521059485928652304841554737681375191525437518062019204519840638477383556150232082239268204436598746306242789590139069584054171021734195963824019847391106548654369969999996366131106613306095864196152120462523279532484912057480436079280365514643879966543172262891987271458302991928108267279697341282510455931685158597472497533944894778641245680866309822990627715317810133611185288352152506107132988105607688752304884171373113142535462317551828155332579721351134302074378023493633887360723131755525266333819316839311115811074705436539313099440671065679435051018511260392476982113641809382173968343306784173332655668581046501372716534462374675295844342085904393085049056845796595775106102281398921610004201710494374235661435410953821722070143517994840729485389564426171795220015723947291940300783332092307581395155640669747589423089038123994925288277135297185024606443425759220695078406401349759275500719609013215394234487106049916722748569303413682606248455098476409407594375087590115941999993508449333000201165655312725336416344833511050921130902083307813249339462421477642165399557776849641654327253683819971328189831158980541279258129391425088226194192282995081230093939817261069194902644983523615955042885194760758676132889542510597173546165842040734924799529229552091482127771929202298900352423585918591997242519851340494101775141209435525745984060064098758090392222673083896807010918308229309711447835270510085890607346541827291578306571332683746865792735441695202981240296690402586411485550760664129781244715067259611851315983977385092119093508933483865153487020587232542417588660573936339748783929851609002232309067376573266753629108881959809021104591916003852918874513253264000456675455246080459560778073075461614592478535092092704301278122379889663788811572837484973175716982246215085657964842708211848664269719842655454065314974453811544108964609997020192729708356695204795781939156182050528102503762211289078002919483203503182454488418911542498268666195930881155485550416577363029084130990909866913458560731030062930805477300431668336617979758369436577630604479467476382594294343644725255484750319049957685819428529437671209919770671202795911677113917769039288081493186896923420276204301802275213411117833526401840449291643350109665336789360883619224229683028524176131205730935004902735785025826381766465987423653938147053786789925018605601735272118258449677738354119793962071022940751724267315089582423712928068202203725187051451261745994734722823517503400566223356746519957348653980765463178519221046430765582822338879088842626463544534756633861890132474618623595845042939890544486547890431303624933047674618588878180654231187894181521840927474340469)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2476181137111960751254120509786,2505885650621572507310127460702,295011698492808666714124639,170161711556881717356112336488862069088,93544669304472197759114906279615057543993112834402,93544669304472197759293213178260216857595426550115,766327430836694257799209693517847907145023979539837284,93546096568499786883982787955941140942511364026725,766327430836694257799209693517848645014786927921901926,1045427858075619887006621982903616464236928,93545516749124625087781108040695624053142682775938,33797732176027418014083,2535602256783437157868979106180,37340155633507913838981,19148862829528684428380894310445446,132938378350962147772216498933049864583,2971192717808579287289848705417,3723869935609855027025559204234,51428221703602957404901841350983839606262843654292504602128779,1328608592821474020621880139935701079699852,10385851610442138243741011269169549,164844231270081557963657577983120191886,6277772283674250041788776641356734343080224188361373299088,34093708813911246156178,522274697893261446858846611,1285058432436388985455629214868030910542229,10385792145795233564399451903832471,766317930942236244042669381567250374731203057361531288,766317930942236244042669381607149649451213464433242521,93544669304472197759114878474321080297934287712666,93544669304472197759114838576965055840780372455835,766317930942236244042668757624916179526827616185594268,93544669304472197759114838576965055840780372717981,93544669304472197759114871220766162610158165668254,766317930942236244042668757622497737375606422534467999,421287737822117265058449897301487111430558468781337652353458385312,6277676490278799311206190801868254849914734703947509838241,76737569289857064456439887456864798499106377497771036675846562,57052578247684433581050851822845533956469697756549384424173987,628634167622509072027155558047302179246295368038526255975392784805,421287737822117265058449897301487111430558468781481776340848783782,3451189148238784635358821558693795046046884922533084527313530221670823,421287737822117265058449897301487111430558469666781367891516862889,2104868619360646600456445808202226472210130067025691003705541821245318763500417450,628634167622509072027155558047302179365125522551726616073961648555,51426725808363923957330309728536440928322107685507829632774572,10127496851972735812275999824790842979971422119181864055214,3451189148238784635358821603327955874132370646421281188598817735225782,2268163684311957738618227798482,231605383187432437619584750177997381256133529074745709720594243313775321985497,2535602256783869521033714217436,54642171181295948167737908682062001702617899843488947609285086,421287737822117265058449902749994938139370867847958697185859383777,231609027633031131771822614921096426166368804352904879465285314021726807306732,2831116607142968058664910760224913062235540867770392805454100595654930980517065204,76335172812563160534509359786668781558428919936918726670955000,1552348742619291164615012980036287350729751855036233585883651078140062846044499787282692092415]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7347280592476941074698726753081279470370952623732011923719579862621118749096746225932525147588950885657151787809422087421782287757541585383296273832638563454927832609344973164153651616184082897190484951450857146616518147617179824434057157647784752090074265361914332542201250803482415398244257888053548389447904139932570507338495772104591947777421913097486069893089902086589562320993665670980524620619650259678107110344139088500554437052889938568560048926790838063645304442715861156419560814494365221991578216608728216476815588248371610849335031891129547166630834700324709100539100237955215746473400925595857196003796322566900901991508117969062583869173544775601857367981798275461850891797613598018665011688702078435540424443239090160239515493111436379841991013274957975978492186457843601208226764482033607518213695461883455850120553584281234116059137533750435152006140212892957226716478849319901767439582297562703232372336421285417139523424306832077669856024406071662256151418957596552458347490607380079147000090156474065303459643007697716658529213245173955497690260552135211269908750668594837743639341674747191467905547660046024046533245526294554497122373577623134209115245490756266608959945668708477853815091969843867206186747370611689524857727234534402164465324456923334722777456393906434665528266607681655300305695620023980092916532232537169323917690844101541416034436013396287219681256700879325994402785582069255521555554519268116175916444137669238260200947745575915682709601063384734124426848862463549168272230296420669005921036742224313960699312523984476949299335810948510139700157213731118928185427209872639152482392559643775999939156638701747495887084278679145017846104920179111537361263722315173080458672543535625695635451141481151187969426387543709395292129142803868628441382655125670530938729574004473226680898326426668423939445527145588125052809089539457176406506204489012352913883138127248987503160925055177483104138655327178376579811772152866975552310383747323345741107869764645330693681183144810260232252691310968822494228549732552339049096591903209622086323346213718977583527865013715237706908421918176192827518753807079271059717378620702625572128088761008552494845837119499505212956229158757986288178352830744581629244558112853160629333527293431840597741318634515698205818918404225888928358917525878714293910421540134628360854454241393518092929848294157777551759458659491419325387776965333800748773602542452608222826851877397154004875677991702544238584426172122998258753303854866257334607385055025843949762346638157804329968788107039382263550208162823778974902278047377472663873331791264002064977764815809506039881630713882284905139853366601566828623673133212288187421340917310261011078972450722764252113444834194202882214466030809542904818187902292696429544884802599757762218486974789823213141826924355336603326158302202620834818145286206174818828776557208364887865565927128981794152826582621683378321627538443669261395453503052072557715490687127344811623114155988343391408136837870371076740483453)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393964740505938774017878806535055207314102,1393964742047491060968185275242673279611575,11419027014706078828047184791113466017582330555,1377620553394256291543318514600877785887431,93544669304472197759114838579621495100177105466056,1393924195968814243651219421443136458896074,618761140278581835774225742951957589497998049570962071269594280651,11419353687772327221542811762227100738617520844,301058541308290037895181005,1246936172300125031148315605062698527011535,85080896392764966083299062066757382924,51427633054704313552667179015840847888988628951255621686965126,51427633153479536425491691510178728971415759415583060473590761,10884010597707704462619776274484246190474933227,28272141502372123732859466208819465558746193765118787504068622020963644400,70000468035439644851914206877091465810967817360532619071475786355679530133938764481214869782278353913,6204245424614182576661463924688881349311298010152319759359]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 789105957361269041522817579526800470921121789418654406333191193898170885360088511473672910323690531110972836932208248558938808461298493873556389413881044763929852511441760472650080745544433607239619164945999487084535171740840843492364060158495399959663017301732691466110339423796104536035651567239707771403764022303979639398332394753462741116419488995271740029474608554544037596049302335579964424120161057428751833710030527712513518227878647365451428790312897423386475383001931662179139956759216462278297729729428946552430985318142588918941795445506128544608158849138190521267885737563918988637379190210259426620127750831405823534811076389974160993478557042602916591073239359025599435932654789133769362265786671824248905994689779139047361343666888900073588452753177039702848725257928606405314179160864159976851478431037686394557618491217344685029844950766774545640785151301393002895698776212565755477916616100564560594366587934258944996795437056979726540710864243252956770538595726026213890448935179611313119841937934639341983077543134906342663665343784867224070185532833138721982325251660669390001453664278034642228056026901817404764579291478957044466364002692146381377249729761825360491318827843129272543741486539973949195346747988865638121204622929726200051152516162906185206259704072209569744496988619869900224530362834108529749336157072048008610581685166471556439219450888549544663922661418178029402147255822743303715426114247319954215201559865659988081132095668281805614627367952686222101071277285103858151387178499041603112030829794029819394369990258646588799656104771386608647221614515578123618700025966829883760238124943066144755256270367501376830168619221695657308549968394843884272298200146261967162971557076984027188240148076003472382465801144659385052406685680895263153959741809301341393592099818650524805687485960161394115301659776310164937683851567674792570743502511998743036363403481327840113582129925987784777839344501754382780733595720921354441801583740379237651974755691369959173356395269000545971585927476590360316045885780500997195156686435747786165056625108856879591451807643224526647655204517216829766537790708825121893197044249184161853781293069297269506686233690929698574360236321125052220894303362248700551775054127530407993923714464170126794495929965108173346717372862719335156541933841064860964642477876053423161686811677138665363722848583111253854081384530046796788140350461041098636621225993536565881118084373355991653703099919267206846810009289799474245513143810604064692759265360873706372170820874541312544031796800293244154640820940036225892601561818002281618851915168967499211455791279857133220879962968466955271815063623139539563254947593790938733957051182567478551172703123337626768923183013616717789152656520878531069085210699878733595830464603286750626950989918492032491605879160323341898794977)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [686226827128751283502579479432819328885720361589460068790657004663,11419228463861300316188257240371565847915705823,1125556497888468730953353583279235253498534277225264609,15543189188885065339446715829967691627645042494824373610141807419794215758335838926335]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 11308893697523333606176255757564694081571399679165103833671039162863786530027193557631457052622156051684791407494821298522072564931989990510592511415115152513467069290652168749746421785210832103661391868662577642670744292921289664720264675121812114849108105421062278470502549252120653848179305210078414053470697430206325650359698166317903526517204230746507715543149236387448671968977923381914169206301257304413892944685208382242393818511692771488652914769578308200507895386697222057614588127268871609887045980430071609239391233205870606470604408521939310963804700611498131946721294076479192890988372621603228293075190975240010923977369254643974315634296846237035993465376271256354454393599095667049818221011661677451973680047502049148340010210817186642825284908612421090805951257248719781519443893756916806890497293433549669621513808737047774905257290181409776424375546760794556586074653325316653550247207959053402520414868450333323633604062809037113520776563474385178395131087946674381269424567669450308952778568687229272276693732914626452375480748277787591894843068628111960476853117682958341351774551462140785535673254586485905707453179055645843361543579741725429602410346504939687505538496565030760729566886845124851560246490842839838824565308992547523672688717617611215271927612645657358989795916754490578317814209546237580922670599289078171393152841045115033790047121344407375100092470491376132994201610823066390445226369929500974732579696781615965538844390694676724078248971125104153555059645545883116136605277869292731903387508598664695745284251442427262225809459732683666760528580305583656350241063375367656714500172388897052947628660399277316719277409332459108240222368073031681115355215187260553207126368659223421432458091801421227127858187106330530126255803818274608286315243446782355527981026289381035836217927592458138035181725710233354258948770216026200835123008969096717894192655563683073367495247248032501639377146256013874990423038573191766131676838038444387277171188338734178477397462402085541355786195412089174123538161452105872170872446192349660353879101710232563365136269461196895478161381847889495762464152966645961282197175221623296989664240074123140301796040178853864654676303931661127733194859639893345983397177222045112733396686889449402582600805062018174077827919140298150361784331800910436039510520594522277689999264140442324898910898068328511820011109572961615423731552789602521057154545949662607261568193646039618007917782075219414898233186507131660790524037368000043929896380616176905235101384967373059660804388472648758033719139317009687954697506968939505780606383422068250924472820709578128594112730991355010881430595719212469252173204956518599828505221631961033273273747705770783736058256608701211207270354830429132038697086625345602508449851115844)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1393924196131113138185662606015280721082249]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 394 s19 13824 (Replay.Compact.unpack 394 13824 56535588330609504043528010457649454477611811349206437301265792336754970430173689991914870874294761334961935663103384221791731747249102949991666251000700620967348954292198186432172621891212162340246574228644907667307237893600112182883793730318874529443138777339714598652475030391587327869964867292475446267526345746366858155410572533176195855678878394379600877322914147847769909134277694927369090641950983282973355615750805561538466693061727608198333473160611968261393189712661550794893035566968133248181598115634324860907285021576262204924307212620996037605653721310879157546843974925041641652516754677250890083561655665169665442052432398895282597883338598787297401777230038117359683565545717786492449536612881475078573506554320074757986579200221477365211587114454788911289443100862770728368287464652274842665981632985051577798338816703339091617381349622415626347377572704311214159206600620330999087231903345304060340112381114930188209083669571095125073796063122682841098456903551964327875286885453105617165757708811660388756072437521169128364980803379640420900439980958684570965979497277047434672388347278750701472767725576624418046859767467395481396958106282959299525763529114858164158266447726428507369814965866019877076776873307373251089772759247235861554571273161591000614608884190837089848690178670684267550864671916141754253845465506143164871790532780511897480438692428638787831048160670821640401110919611463962713156429222812700993513221750005305593465159055809336630627791034155947384463079853533517739766440598862464686540309375676701052899767904306098435692050363920846030980202948724791336834776060004737515997011106739309188914240834447528916604468285389041027847963010762963339682160687897372954380756228667621731353255517874379172176867556943865323386323513195566765781862260324606684683776625552534505643937696199780188864553720242220680708806266615852519490587335079427432324961827225611242753974357326757120383399241808188725910775075028485441008049727319547440682115144790629687051644671292107996239865967302896253378403988174386841354271584320861784559920036273698540330928759942354764444715653269757)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854647028449655164394829361108608096873738275913728 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 14217
  rw [show get s20 14217 = 115792089237316195430841143854647028449655164394829361108608096873738275913728 by decide +kernel] at h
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
