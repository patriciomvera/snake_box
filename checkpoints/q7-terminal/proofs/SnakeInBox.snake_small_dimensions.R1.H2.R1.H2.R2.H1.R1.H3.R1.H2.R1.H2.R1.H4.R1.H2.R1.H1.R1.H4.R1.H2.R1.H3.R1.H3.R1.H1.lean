import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 11545476112387))) (.fork (leaf 20342374440963) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 41232558546947) (leaf 41233498071043))) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 81000834017453136196747268))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112711552966797) (leaf 25840603766799))) (.fork (leaf 96217938927759) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44532435656713) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252833928))) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 83023128322179))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 29138736029715) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (leaf 117108257235091) (.fork (leaf 99516339626131) (leaf 117108525670547)))) (.fork (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015)))) (.fork (.fork (leaf 17044108140563) (.fork (leaf 47830836387863) (leaf 84023517546408279781031942))) (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118209782161559)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437673615379)))) (.fork (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611)))))) (.fork (.fork (.fork (.fork (leaf 120409073885339) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (leaf 120409073901723) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (leaf 121506840682637) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732))) (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 52229017165839) (leaf 52228882915343))) (.fork (leaf 52228882882575) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 18144022437905))) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201)))) (.fork (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342700049))) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 106113677910173))) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 1335331))) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 55528894275619)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528894275589))) (.fork (leaf 99517413499043) (.fork (leaf 125905692565667) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 8412526037914533249156))) (.fork (leaf 1368103) (.fork (leaf 25841275035683) (leaf 56628003282983)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (leaf 8486285992611741450374) (.fork (leaf 26940786647049) (leaf 89464347826477860678582308)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635))))) (.fork (.fork (.fork (leaf 129205167055019) (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042))) (.fork (leaf 130304007577771) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 130304812916909) (leaf 130304007577741))) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)))))) (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 61026049810471))) (.fork (leaf 61026049810447) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403519221927) (.fork (leaf 131404458762415) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 131403384938639) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 62125695688745)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62125695639569)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (leaf 132503030849709) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 1466419))) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723))))) (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163427)))) (.fork (.fork (leaf 133602945163411) (.fork (leaf 1482805) (leaf 33538661720085))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493))) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (leaf 1499191) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 9150449853405299277976) (leaf 1531963))) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 105015911211163) (leaf 7010609527555859234970))) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))))) (.fork (.fork (.fork (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (leaf 35738222026805) (.fork (leaf 95509714830349899919622172) (leaf 106115557187765)))) (.fork (.fork (leaf 106115557187757) (.fork (leaf 106115557187741) (leaf 103916399665325))) (.fork (leaf 103916399599773) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 35738356244527))) (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705583))) (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 106115691405495)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (leaf 1581121) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (leaf 96718788228420168508112928) (.fork (leaf 141300197695665) (leaf 7121298999747529801888)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (leaf 125908377182341) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 69521130762156212991049862))))) (.fork (.fork (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 48933703852103))) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 119310502125765)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 114912455614601) (leaf 74))) (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 44535388921925) (leaf 59928820162635))) (.fork (leaf 59929625469003) (.fork (leaf 121510062301387) (leaf 130306155323595))))) (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 44535523139655))) (.fork (leaf 61028197556295) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (leaf 132505178579089) (.fork (leaf 8855446076609906966728) (leaf 133605092925651)))))) (.fork (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361344659))) (.fork (leaf 51133264076821) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092))) (.fork (leaf 1761367) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 53332287348761) (leaf 66526426882073))) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (.fork (leaf 1794139) (leaf 122610379350219))) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 122610245001371)))) (.fork (.fork (leaf 120410684874907) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 121510733455517) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))) (.fork (.fork (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280644)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678058756990325784612) (leaf 9003074085041039229092))) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (.fork (leaf 128108608413863) (leaf 127008828350631))) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738601)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (leaf 136904835916005) (.fork (leaf 136904835899593) (leaf 8855486620552901755048)))))) (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (.fork (leaf 1925227) (leaf 59930564976683))) (.fork (leaf 61030076604459) (.fork (leaf 131407411962059) (leaf 131407411765419)))) (.fork (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (leaf 62129722712165) (.fork (leaf 62129722662989) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 132507057823917))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 9298240007368016167116)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438324271)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 110621361574202983892762670) (leaf 132507192090799))) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 8855513644349823500462)))) (.fork (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))))) (.fork (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419347177) (leaf 114))) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (leaf 7986896995) (.fork (leaf 7986896947) (leaf 8255332435)))))) (.fork (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 16577896691))) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 64329148571733))) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 136905641320677)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483732693))) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956283577) (leaf 141303956185273))) (.fork (leaf 9187586568371679461560) (.fork (leaf 2056315) (leaf 69827243696187)))) (.fork (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204578857195))) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))))) (.fork (.fork (.fork (leaf 138005018534075) (.fork (leaf 2089087) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023808625))) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926621089889))) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141303956250817))) (.fork (leaf 9482770506747171700960) (.fork (leaf 9482770506747171700928) (leaf 9482770506746634698944))))) (.fork (.fork (.fork (leaf 9482761497348356702400) (.fork (leaf 3162371) (leaf 3187075))) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211))) (.fork (leaf 3350935) (.fork (leaf 3449251) (leaf 3482023)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3178765))) (.fork (leaf 3375377) (.fork (leaf 3440913) (leaf 3457297)))) (.fork (.fork (leaf 3490065) (.fork (leaf 3522833) (leaf 3277077))) (.fork (leaf 3211543) (.fork (leaf 3490073) (leaf 3522841))))) (.fork (.fork (.fork (leaf 3244315) (.fork (leaf 3359007) (leaf 3522847))) (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3522857))) (.fork (leaf 3244331) (.fork (leaf 3359023) (leaf 3457327)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3473717))) (.fork (leaf 3359035) (.fork (leaf 3178813) (leaf 3375425)))) (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3178833))) (.fork (leaf 3391829) (.fork (leaf 3539287) (leaf 3440993)))))) (.fork (.fork (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297))) (.fork (leaf 3391845) (.fork (leaf 3457381) (leaf 3342701)))) (.fork (.fork (leaf 3244399) (.fork (leaf 3408241) (leaf 3441009))) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3416479) (leaf 3359103)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3441023) (leaf 3473791))) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 1138823) (.fork (leaf 10201653272) (leaf 12080701492))) (.fork (leaf 12886007872) (.fork (leaf 16644104312) (leaf 16912449543))))) (.fork (.fork (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 10201686040))) (.fork (leaf 12080734260) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 125353990062096) (leaf 138548129792016))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 102264782405656)))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 138549069316126))) (.fork (leaf 138550008840236) (.fork (leaf 123156980039726) (leaf 138550143057966)))) (.fork (.fork (leaf 105565196386356) (.fork (leaf 116560312827956) (leaf 136351522422836))) (.fork (leaf 138550545711156) (.fork (leaf 116560715481146) (leaf 125356808634426))))) (.fork (.fork (.fork (leaf 138550948364346) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (leaf 16912449615) (.fork (leaf 16913129596) (leaf 125358553464916)))) (.fork (.fork (leaf 138552693194836) (.fork (leaf 138553498501216) (leaf 136354743648356))) (.fork (leaf 138553766936676) (.fork (leaf 138555109113976) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 7 0 [3, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 6, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩,⟨(m.upC 14 0 [10, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨(m.sepC 31 (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.upC 31 1 [27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [43, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [57, 63, 27] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨(m.bitC 7 0 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 4 (by decide)),⟨(m.bitC 7 5 (by decide)),(m.bitC 9 3 (by decide))⟩⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 3 (by decide))⟩⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 29 0 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 42 5 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 53 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,327691245096972,362875617185805,327692318838798,362876690927631,362878838411280,433247582588945,50583172648980,59379265671189,332092513292310,340888606314519,340889143185432,464034445496345,464035519238170,367281180872731,376077273894940,376077810765853,499223113076766,499224186818591,57720213537,62015180834,62015639587,195732667797541,160547220000806,195734815412263,230921334984744,195732665831465,477242008440874,459649820430380,398961164933269543421546542,58794086447,63089053744,55033827377,63089512498,63086891059,34536232497912903700533,178141555494966,239715280654391,239718501879864,486040249208889,521224621297722,521227842523195,521223545458748,21745864766,29798928448,208930563919937,490439906529346,472846644777027,490439904563268,543216462696517,490441517404230,486042931925063,490440980271176,490440978436169,481642737930314,34536448719079703908427,512434432610380,508035312357453,525628572143694,239722258862159,244120305373264,525629647851601,525629646016594,516831405510739,33021399125,31409672278,33021464664,31947067481,31945494618,33020285019,33019236444,26576785501,66311589982,67385331807,65773604961,65772556386,67385397347,66311000164,66310475877,67384741991,67383169128,60941766761,60940718186,56645750891,302267762492004626020765804,266113224183917,266113223659630,266113222611055,257312834621553,257308539654258,547622564827251,547622564302964,547622563254389,538822176313462,538822175264887,538817880297592,279308438048889,266113761120378,266113760596091,279307900653692,279307900129405,560817778692222,547623101239423,547623100190848,560817241297025,560817240772738,560817239724163,543220758712452,543216463745157,279308972953734,270508584964231,270504289996936,560818315169929,560818314645642,560818313597067,552017925607564,552013630640269,379611858025047785011482767,295012731564574974149791889,2525699939344351588941450088595,25962752021863400147132925538177172,2476109802223759511185823535255,295005647204103767823323290,25962752021863695240977312612389020,311907879299243541086212254,23909610725211147210911,6174249120,10469216417,38390698147,40538181797,44833149095,7248122027,37853958317,38390829231,41612054705,45907022003,129756600832180,116561923903669,116561923379382,402469848453303,411265941475512,398071264547001,398071264022714,411266478346427,402469311058108,402469310533821,33650536567599693697214,394124871286943072905269439,33945864629959086248128,472847183614145,481643276636354,468448598134979,481642737668292,508035851194565,516831944216774,503637265715399,516832481087688,25962752060549764190503219527389386,2525699939344351588937154597068,110874169551,116241502419,111947714772,86177910998,110876397783,102819729624,139587144321126226558567657786004550357399794487514,3733767402735228284338795843803,461828554846805744978694365,461828554846755158853521631,473913975381508598435877088,494455678061052546466844898,22068380863841420033864592079065315,2060145022143449308805405741284,2476177510334592010144664064229,1911606725867492890238977347815,2337464144601039569515252420840,116243075305,301056917940763964056211691,461828554846805749273661677,2941442254491758925938220601584,85080896343200216257398988732896514293,304677201136762222947602680,113023684857,2436495720376259463441191375098,297423793991242605182685435,28042366043830084112637,229723062631056051436032254,484784271504135513069195523,304677200848459262922133765,3733781915305984538622388867336,308304126367774272855937290,27747218134252147839244,8600633083084024076584563507335441,308303240906006947791933714,470277161668759962972721428,67797605706495997883648211980384342296,301055294375075096216506651,24015571433298488652639064568369436,233350725533615477018628382,3723877189608053071708579172640,111948763427,37192869928888724754725,301056475002715806500065576,3050424501049752422387882791209,82956292394,37634727005355653271852,193449531919818659144962349,301050276302176920407773486,114095001903,2941500292524776632087035253042,99062419764,284125610047548079492993334,3723878399419406515654096589111,1881880445346907620353327534392,2079960525695456527984223686969,2109671086638305654581802668346,696982703330274003277621201394617241899325,302259054529800367040696638,2466273982050450724810612576577,36749283289814641971524,308303240906033336071000389,37634654943360616010055,114094805320,304682365432396756484657482,302266581756288516842918219,307104350853677382243488077,101212262735,308312391481982579375968592,301058836456188620449812818,24989077542822864908519858592584019,70456386216624323759461067773664432471,372358007887384040822149465,115170382170,59818018515166774244110451217749119328,30992789678531565930457468298039650,30506011840789780536677421177147748,70452816175774495827795735522111000937,101210689898,479958604479581744309408108,70457359891139638563532955323616924015,110873776496,696975387951878086046353748768250269405553,115168022898,1911609144309554032844085170550,1938453072505124126963317885607733932200311,28558900509164714169720504127623546,3733752895034952956850417570171,308312981777792938081489276,1911609144309572047243131654525,302259497341767518455140734,30506011848043778176258149627236735,22717170333583424789525594194350464,3783299521304960605267365433730,2416735828444972180940004954499,19797899912666431536179420566294916,114097164677,4209150892753042071183292895622,37635771961429442105736,696978715322273227601225813210044405649802,227305210955793596409876878,3733781919733707576651456385424,3723878398533908723922275438994,1911606725867618993227567108499,1911609144309554043844301951380,2466271564641623431916009689495,13470989573612521290281505942024016437256327578,2436495720376259463445486866843,25962752060549764298616000473764253,2436488466673677724694029635998,102821302687,301049685988345562901713313,2416735833167861145130045182370,30506011840789780536712618435154339,4169507788863406813614371508645,113021063590,86177517991,301050571450086497807176104,36749337333016075899307,257527913670278155382722991,4209121870120538982411681272240,3050424501787622185336264855985,33650104151658132509107,114094018996,110873252277,25962752060549764298607203038302646,295005647186089369313841591,302259497341767517918794168,2476107384224474260752938897849,461828554846790343225610682,2416716485041508486718147039675,696967412583903376551116235834102146798013,24015403004543193405155310282772926,3723878399419406482655862362559,251480184924657299323392448,29856974723800044570495402229895617,372366714822651027402133954,372367305118461386107785667,116241764804,29856974740725743914863152077509061,30506011840787714231125196656087494,34831632655246777520585,3050424501049698372594478256587,111949287884,2466271563903663596975080739277,23204334447303388507430738125689294,3733733552221550857218802979279,25962752021863695096846731642180048,454574999821002989960434132,379620269776376397172642261,1747775316915505365225059051482657567085020,85080896283817780883480220993607143903,10304662526724178028491843487175136,2179007819572186580172700783073,116241961442,29938104371886057809117016161915369,114096771563,696978714916565619247766071659951260045805,2436495720376259463439580762606,19959772940113096557003625862894064,2436495720228595412469614744049,297423793991242611088888306,36601258895891119215092,23909718829193849737718,257528946796050265823351291,37192743608169986167292,23909772878986988360189,32321614270791040504319]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 857499547948311844588324780569829108169809199856432782725083588417646126353065862424443526294107208521176760243886085300339436294966263984109393965612639603298404717820490107958419631704293780686311966680947261748326125909031296142908624358859154156384524754036485784899073814164158779937328431413539622933992065509965655521107313520013554923793254001778201884764852680457446845483698354190750285823735941147157947248479905707990397192959622707212625437482101061073206504073493708770418633071683956507160712435708738001081129194132199856703341861725862751754364187066466076538293778331065761409231947596278184149542073504174380150732516333238108846435749480489169272663406388006427189276609773554121405818403555899623864888974676434165657875000881287275461380722770670227218563998746056475717097972930925925458302574115344548660436488297297234766461187141541782584549180687281389332594126329575995336568231286348374622264752840479468503093319160929892886271103697895494003460997792136185551179466973170807084245248399097511410758446374735622618208847210882947938749049273052389221718814441583471831657976030501667560079991432372461321774691888426206572326405138264928426113320652532014244686576022386880851656993637312796501898486783886719561533249989654754362400692986309413553567167550252331472247027002749646101090258914848566039182744029737156282001312976971204695738705687476167854942632928276492810160173389530560513195299869734217118321382487852717945468761792094202019780595847165741237549042537105312974853494013964894086019832180580663629046082193964832292577929050854001069635414962686962227825785462974059962351229757207335309233122587960380917080843352182038121127995394389241712260908181237772270240076453640097011229795611841762938078430104328302493854387871729897808513903480481118270347347772711921022373393065532900589212278491486104826035187227663372899244897538173381201794680728649571198476992384039049957354501080032940632336628648523952258766541952143340026075301750926428948016229580727563386027258207696427378035136000045092599107696519431400726100040659468719581227286512344733345245861544125960909835707091421964720365127795891366438218353203107271603004844666700405057007292110806563292211097733533972347521276240925263483285301588691047650556989783772489018053796613148533893048027939136872520369387929780419936827154293680393356095971012011004743564918205341813402650715452678822479730702992231691502476463286390654086003884711514600005124149558491864425843234816028437452827828425791731036192164985120198774527620798505710313973094605006513335581837153276990784669030979934324315685072989077249574404019637837842553399862721128951711020868394212378674587122506740662608564540412983320042200290526750913390720758057580583325038521758201180980383596840535178456505432319088152345187903232621051171757896903802803015770551439081943775722065181533816535361273307718442787518050070336786981402676611503441078385136292535792986543095939121291333710209694983990746147600213554747378626357941395405230690611304300853947450661970185235135696391916257721853422024830311410688075210019015134141513358856800054391505772180573456035565121028060033721188735118936794849968862928690492397612488748415277335843032658971689683572952483963945269122210498939552042641534904562595186558930543133502661955673367893519916027130993586459666900727403817891130244693587262399297895920679889926246917913977549056712712438247300184234057542491260068843183656155222771783187016108598673831105378039466963757780577864881747103411594206489405110942828062561270960190673279363108641370437522453924397041900095654977665577562153142189249882379341159624849429064781510556937398067051012827797005060866848739144599648979621267209369926722766843930740238440115859221986803936773596600896060655473799169433960223867256983048722981633863775316025662389460927676840951107421593769536964699571173311293982027668067453134018216892068059082932357940346115289035733907854716808815223351082211750852344541878546668958540818403602508974487176933615658898749944516880430377330735082768050369636822207566476112580159751739132338118765685733142648154547787238248188866015192673565157515360313292272741725930996122541677491207957348801191358220451943338567662073741894665238450657495614466)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2416686261896018120985289527808,37191554706249824997890,470287197922664710911758852,295010370147117757173961221,30506011840789780536690616122511878,1911606726310358863196350616072,2495988175674329233449801355789,2495977296670424689204506006031,304683252407503299255603728,2495957951495839348138069332498,2495988176117267398141362967059,32174472690159508328983,34535655966782998516248,33945143970446965805593,31583672463447323906587,31436639013189729227292,308303831273912288226480671,302259202175839138057458208,442485446296811935570006561,336094070185633119124132386,308303831273901293110202915,406213243949297436000260645,301051014243997462827766310,297423793973223807016079912,3723878398533908715125376586281,615297653276973453119082750339033361289773,493256788495342665231176238,493257378863210619048628783,4278463442890525758129441542704,115167760945,475112864947218479671546419,475123491568991181428036149,304683842775380053729350198,304683842775380051581866551,304683842775380047823770168,304683842775380055876833849,304683842775380050508124731,304683842775380058024317500,304683842775380048360641085,30255578934535570723392,34682797512225863111233,37191770905423170638404,37191770874636845060679,454574852247070182097588809,2416739461273719756116578144847,2495970037949571827925086245456,308312981777792936201654865,270825064199759061132022355,2179007819572222628763344966230,304684876135376720401666647,167501876381252576642141175260605452889,308313277159845700336226907,308312391481982578569744988,264782796933714012697236064,411048357058066173695496802,101209117287,2179022327420179975438831587945,3723878398533656513547049144942,31583672470044662272625,304682365432396758633714290,29856974723800044570495395517993587,37191933081186291552891,36306615475246240862851,304684285785505582305645189,2337458098201018016701543387788,3109858921414632362678089486989,26043881727984345999176293940335251,2832520458062155433599218324118,2495966414124240683920609120919,1372164733921243697718715354883735351595672,304684876135352544301814426,2495957951495839224990887973536,2139420334093258523610740036257,2495973669155005983987504911010,22068380863841420033864592078934691,32911838036754411623076,2337507670653596706381431476902,1350402617231220314772453588674158735266476,1350403942564537833399225782042702287704751,276876482852898336196399792,20446521034649104544788236761698996,1372175371153080703493960791787198228599483,2495970037949067420368774238908,696978714185903634628921937929201616294589,34831632655242214118079,25962752096817538851017280992875201,3179184781248089192591434486466,286547741313379242513240777,2476109802076023400422259462863,276876482834883922386096850,308303683537808117436682965,308303683537812519241290454,28042438110221288936152,2476166622032429292946103636700,25962752079892577412441265270199006,1862070986719092325309359887072,2495957951495767167397923787489,1372175371153080703493961674558696159318754,285334978570979689565917924,31731534681601819611877,20447016297717809020825648517485286,264782796933714014039347944,259947093583189105867264746,2476177510334664067738701992683,2436561009897618968197820125932,3836152894397205858900489783390719197829010157,94766928623,3050424501049752422387882267376,2693894148418124077380078539507,2495973668416937963698935173877,301058541308287839143498487,2515798842195018682143766090489,11330150728247880932178444116035232863736435452,3793161928547610526922280997631,4143813095423578880,461828407020607583086940929,25962752060549764298589608973472514,2495957951495839341540999566083,4050661917871631396599383659269,3050424501049698372587767829254,24989077562165678022353925388407560,37634727000958949561098,3423140386208715532,37193104124839399691022,25962742176372263129399068762051344,261155133526676654541411103,222466703393909317098967841,304676020545159103629890339,37193158115275281666853,27599482034482358162214,3723877189608053051911195857704,85080409446566169586263853060223275819,36602447773617727247149,301049538378364176206336814,2515798842195018666734765609776,2495882988058697252409719001906,44214974365898902536844484252674918008472383722292,2387032521352044518912463147829,2416735833167915194939288621878,17039446328262478808116511819330506884757197623,1372184012271006896165167175279999071425336,3050387024349290319090063020859,297423794045288006176936764,31584627239762734584641,2080010538117978362873132813987379904910147,37193049852944377844549,295005647204103770776638279,36749301299813494133579,257528356446190115056554828,33797732162838648165201,3723878398533872664338930373459,264782501767774641478079317,2268154009510857614275298366295,3723878398533818623342425707352,33832128924828120125821589575045982,304677201389016578637828960,10385851600772502340019491095221092,475123491568997776618754920,297423793973217213431911273,37634835091749663347565,3050424500459348492647939052406,295005647150023189973275512,20284826335851861729320266833138553,304682365342195000089023354,304676020346983128644850556,37191897052389272589182,22717170333583424771511195684868992,308303831273912283930989441,3882326258719940343936451810179,2317652268121603055211787490184,2525680596383591735890014737295,304682366567314860652663696,304684728597325395940742033,33945143977044304171922,307104351286161486280266645,304676315801078100364235670,35126834603619243168663,2495882986730441607110083875736,27156868263103848158105,37634745028553745961882,276871021877967608932832155,233350725605710460357809052,276872497851709278186279838,3050430545678850488933465330592,1257893376615922043660958733221,3783298311641415384663353430950,167502931086372308588680377371845333927,2990941722028486155076035449768,10304553583165017636569135665091497,10385792185696870026159227760055210,10385792185695836269885367168308141,85080409535713576568276696927619388334,77103662238254380351997456043677520815,85080896402689045958097187395152942000,80427868191265308566993721445680714673,80427868112026271033429461185101337522,169496691514600756586147933799960253363,11463955216057011192703168221768166731224585140,11240931428523439456276528000823708879656194997,59819560017913150879960194246011720632,1328590646215161207247715620122427906003897,28042438110216990331834,226095842306254599969641403,2337514925536680037839022494654,696978714916070380360382073191302124803008,28042347963452552647618,1911609143571648241102979339203,307104349142298525773632454,19797890041790804217986280237175753,25962752021863695295038106232689610,35130401162714250326662263813968843,167501876381252576642141181860091139021,296213834703536110908838863,2525695107773648283055474545616,308304569071606643158717393,20690424970430247865226499149566939,1372178028959777610399644011466661329507294,308308849382854663074550751,276871169560024181851689952,167502931086374726883041464399223985121,85080409416844729344488270072202433508,631635859755516942799583328910709858898917,37634727007558166057958,2386996251363792715008245797863,36601582976923270943722,10421448635730333354304192562361729984118289332432815657966,2495913212237403490829914215407,11374752235927502747541044360075759918176408560,275666375792860923899843570,24502408684908899884795727566803955,33832128924828120053757395245601780,26566049797667009369077,20203696714369596246749858442810360,696967412583903371714232239643079863735292,308312981777786339131888637,5709682301697571530745411503067556399972750335]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2624292691338464229142313028224545642866492030593931649986525008670830410712134882363414680520785293275364682095404106231309123888416092468518131253499293720624876874450072529970121377402145726669715564890207809597864577746161778687593078069370348787027720639173237888621420376309046756633005233658683682104883953500781499272997380718777932423800765556688182649486042349194209515025816446012274546791051370951474108927895995885230166025689408083882947625830617381358618006646878312482185533828088591330947325389792814150713435770637012461673528554562683407145276460695800423699011613002823421215898913450109011931464255098952559930316567326773272025923971520141999946631266479747154565817150894326004635976311904643320962331899904202679779822169409712377725977585720640577979842578495959452259687125758930244468086140474341071660516447106384078101913279229897259351471761391542030916772522664800157204880747626368044677486603348507405496600093884006950471154518413686652553706041487287850170218449876460099411980946963286115065484908880248919127713531497018873054305960530905986186634662803351753132843475907919527702494805126656910515267725710801358896892726733305948672053870532303861133685210977840228541008869071182466638458489424185201320696815205350712423268239813619700310463877240103709808815336396963125146083800470034981340141656638404558210856439176507779033578605463333960779950948452509641345359678520709275609309313153515234079990882741046918691786290600257168050722941475939794883954039564838858554939276474137524880483136461897591501289948777460800561249882244268427787891436647684904166911294203487777609208427038804605459763039984042524954176123503935585893514054514596324425872866562968839834535170422095941727162604414064003094254018113338910664909971376055171788861543009170504481166539146093248660320961829060528669344397135467364754714350699013036117912622193283532285773188050479040539390395713703741107834964677636069681278497656362822098414820707154744959296500193678710826152664496833882222073340736793332104828046801907247642874347827221671627367629478305950888573292636378837347933260212584955386644063601526341855227126343990076281470265722324628168604775178193680720551786576770123757088832757225807530584522041842437974429160524582594606456093256762524622165521931982873501508104517542308569051163146038068261896550275705648860067005864922159235006185098410738795580223960881151447808797193587416189755242566113158159434725875235621504767017626378086432959476342853112875381539766470682622687241619197057638613341280202806685926361646979354444929161579038044405927729408006519969884496238862411102535710529118065640616341142976310930500726196734669636815536623676934953267972019338069969444361354763081325636363265175212785970289799544991213928992383919757654216209928220505190809835767607582675664252196622742335151681404578265420119675680426258342758626838853798835241538568481871616431199757881693714779247577601663035396811176248302210084342997563286426527343929879663512397143123073201240214361409899294412455176875128371786401394587991255991531875382266851242418656091563940881425781385337198481860388172080515986041333098981678616818376577636230346929004372864194619167640295542549855840346498869555122788989581255517803924168594388019817734637988000544220336493117485263763552316970488837458497696936716724604138079855549973346888711694241456548696809157355333289289504769674890339828055313132486643247584141426296911783701016801505567136835276921077937505044389439922338841892541620455776075080254989107840643691933065069985619784074581784926851088677517075202307391081486752772381560938221674601856079849618414896880957921160276226312451988682314878381234069668024861709851468892014533458832255855875688037846076955051421153916179070475144284973158197605851778454272900500368919115863307033910666030161375274314371271824514887102318713726752691485542477558336573457579057297768898168142059559073014842016045913212184541558214250)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696982702843971547809843369277776825291778,85078462147038648756967722251363062789,3050356800613450073411470660615,3050424501049698372592063321097,233349692479933945427301388,276871759909884336914469906,301050276284162521898816531,233350430349677100989060116,1388519559238378220914924531049771025962007,11374752235927502747541044359643343983325615129,93181970262258300669652633475363126699421731787808,6179758424688923554640815565681032871873759236540111655972,92816594765790689698197118378872490601025801950248,2525699947904559663630645040169,2079954478262417318041386325034,85080895838114635599865763428180497452,3050406366572054293003138372659,2525699946428766116524559078453,2495973668416937963694640206902,11240250757438537848903523393807477177340531771,163513705180270131314024237252435711039,10304583293725960377582953639679042,85080896392761338715544414417597961285,304683104094883408097711217,6302376021042211088395209898724916969835857266115247117749,25962752060549764298607201159255478,36601078573765005448632,3050406367162404153156858844601,27389445893480060909144339426238488235380178401903787493740263501106288064,128622091088706546979642891466811168208371040654787,256319723558434733344593348,301050571432061099081242053,17850679645947489401656219202360776,51629064364377793236133559490354519816895933073889450593129929,3437801323762922980910928693978067664709500434269493247899649499600331,3050406367162458202950262363597,3644650234838854613822638233039,1372100924161159836550294088431597357503952,3109815400085126236027799541201,285341177433676756256200146,167502931086372306817774931897218897364,3783299521305122741461758973398,19148912316906225125729595191334361,75109576449610175839352382375251351003,10385851610444499426982449850389980,11240882413238498184409601991469395613293876701,30505942506474107692912768907482590,1372174040951162777779170008791915863872993,233349692191672781339006436,1339503611224640976504080513083081382499814,1911606725719900918852208072168,284124281611710407660213738,1372100923837037464812196194858901612664299,3892388151119561121088099456492,3852774069862428952291327481325,3971616313633825458681643406830,4040940955835103949117681178095,3892388151120858316129786271216,4050844476148089796275187357169,1372100924161595632552470349621213110867442,33184517948615039696481964414670323,92080134395510579649472853727417720057533409990133,3892388151120858316130591348214,1372100924161714489304828113790145770231287,1862070986719092312114951919096,11240267116250159430241372466419556529138243066,156867889700095795934810904444203832827,92085130127270259413286251786295925848222361064958,2456291879048811208141400970751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 121248152699477775798521821923016101075841743000028670392013207734072293934954607929772364236923712211826280937309393932771745170016659149853460730306698370598077226277576397019855326398318727071878702227156370651649716441173547339181613578636245435509443776237650861176215877684008095546031172833292882011492562545172680233050139094405509710490929335358112895308734385832270126103561594089610823454060116980401917159727301586991120114797030753280357823319882939695152536352821333833372165563478142862405859691033154711410856750568251281858780473810206465845049414094856048069259995072328094683179505648747154418724100874002670831582059047719950766154165775328667496681906474510918477211043950413458765293738049634759146514934308513648144029128131067184254851333093676261739550925916908702125746050281424796928183231909015551648179558575786464549471735590082300844602731645720078831225257477533843681309738129329838802834576960900085000413171620971642793976831247092043074557159302204204565868531188110207116039299765502814395543305576873142911419145894259631141199229182973452285018666661964649019049645492654907815980606067523782874712593550382977139557919964878017248866876521311729173151375927151626069193152095688119593658056108775561379979778388383873671945253855410945978706930364378439620741053357106731955254153896636734746148488825802933783924090972033457352796037355650416581945370143491874088009836431548849465697790313383318857939775596077677458979278648766726941411923899190133171108614616126480045516763859113481348535438078254629431290598294792900935310601716474553388728125558010971816144306013770673274048316406684706752799743188886988858774055214757651376471887318082377450528605277706633007256719241309736769525614884069421538556743633176528245095825765087741696338641535335736840097759671442481372643943471336688232482016410096732319532247841688218317033849883599099841601725174249376580538886543735852313917643448437226774496537971104191454754584189889894375298616555530676300231686023393434810558724018309839423879433223470657610814945303225583724854953533317349584797013091808916826142727573728912318573228862173241573876051775668141035697551758298135570454313791048488668189934325448523728622942247702492477775944575008023209736004526097500468796679016870314922190041941549918948710106948099518153531730226742426150380352360336185495113272306211957599060577701157729666386508622705967398095657192058162433347302614865130709060762637582484147550467114411298459641503877397615700479898583454629164347869814685032016855440885400720586255931193827396855142212907474894173891050097382707736978563933903800633661799844567088859759472597055140638501926899033010438068065583647536262413865085060089935184394436359114194439780113253239687445803755502630355397003039931323613821832137204020433713050526773678628437382163085065418955729874227914157226758742656427516733804156544222989437989754773447707485048245091987487116694858213537049904093883701090191936651681252224551859553270310538692781005131317192869499038006775732539906676806561435646600490913774749778182616)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [299840317266700586930935296,24015492194255641885658020816918017,295005647258153567938287106,3050387024349344368883466540547,156867889700095795934810904442861426181,28558900489821458171881489800271367,308312980876996044913448456,85080896392745624008163101531878462988,2109703727635435256167126373902,11240250780701975054867291714430355548848461327,25962752096824622490822376517244434,3723877189608089100496201881107,10304583293723303614053386203895318,1257883702847407272653900191255,2466273990020326920764349257240,84415876746691316183847136778507490843,27156904261108635735581,167501713983296235308009844139114763806,304685908918637765189998111,1911609143719132115099280381472,308310915688428876219192866,6302376021041809593298578594391695092338944707334700832292,167501795152571702976023689922867500581,233350430349677102063457832,28558900509164714169720502517012010,24096770396362970170094374273717806,696973397598874853084086703286658026477103,29856974723800044570495393638946352,1372100922376188929839558441497397657998900,20447085566742779805429023159227959,222469064811362123680355898,2693894148418015977794882180671,218841106508680543764780608,1911601890016640443947690137153,2337464144601003520923533874788,615299647443525319996192575471843457668723,2337507670653596706383847397153,1285058431381456079921341849630519538652965,37635645818847963879206,33797912324418076841767,2525695111019770718121760626472,20284291498607521620078488072296234,6179767406347101940010918848972624702566402539257818126182,92085487200565518646123275914598754409809836906447,14273696614717812060149832026570727584656005078,167502930630754755721655959489313642458,51629138007989645073668588268569242390096976053603850452768738,36601583168238294177775,1372144793229409630350164042316682952054772,299841940706057737695696886,1604554069186609504696944334839,304675872592813961407404025,51629138007989645073668588268569242390096976053603852600252411,304685907621590061551491069,2525697520754337945055145531391]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 75495842328970594087923430015216274896178439484205002549547840981360892768394694660943159882269773150244044372587185088557758991397803281341032534594359741661080461625857612994008403868120554401752874908588350259159187222258836670867162076940997823463204017140144866548609866544222736508059121111154344346756748839748366837181265013608901025227853147519705318967018802168274208642698274789432660314175236930935354526107807674646073862858936834936202913454840577094430951236669640768769231714751398960011928669758757403732879333648672211564536696223133002070026385782393676601541032184581677766047183035423016794076340890700747340586010057468088208540016513992152603154094185516388484336406349686122650802824778426036131949546304613377577854905085871600087246595743609148417462041352905100684244233750757295249055094069689739780659878412136909122255953304369461466719503789118756281430130206147113461573156684819396864691120048816055951225620797254252504334263256857688785437415717367768470790411776131407377141196293004209684052292587310812025039915823709462371211604806968994722069616257796303376582973243328722700737373304182428468900926692338923331273261021023725786640594986776906144767053866935944273838610945707052461804870986520348999747469643283501543601368271360017176889256522746327270182698038199612282307407891528437522420774344028574623538196270975614450944024527126643649067212148221907560588638930000723246577587124889734666273476914844250723981594984936634853590862468933712484486946432333853912853617983660427426340027927121149949169032100596933244255064140772709972311685425503178160535824192778170764657907524778483050117768749104175541744599432930936561767942552376861981639865986857211085198225153730511080870064603581969942268912148044329006776707154941643825406704510987086272141412588846260634311995702593140129890260813551690555933838184905312480849829179288368648240485433627012765654550985091590673926030385791432588625327481837359093056497187710034496604961547593630755088018836374505564930145429972951050752503799926897413491009335303554728076936502147644566396920900447672709210507715752187288142914244311747227572623300735255158456139192111670794149089668535149402475675115823070538122106540336957877948188427380925003809980040172757955005076831363731897760032965227424187777852398389705922324940380304000532498993820493368229881740522190542591235944411340050827597162224413473387517800695358598115007337225472724253261174964229925485708080991334392294208659363214544567553539582060399007396374472558425458831301106063076690083554323119036176672746059214727017328262216238745478591392270644473712922464640578326385216414977919785888423595570557864189069251125777990786797452174559997194802386702335939325136696734195351538275214871237624605553313839057927045411166963852677964921123062112482819310223013139615366669988498674614288372521668903605013672267119858295646739145111502802430995532542258447662515052952354221056974072587396556685551301484359855609480216943920604840701443396418661815058695258148124754854255267696)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [304675872592813963555411971,304675872088281060769830916,169497016508529435760684603165378484240,233349839945800144047216708,221260138991747494505650246,75109576449610175839352366977792907372,36749301304219057395858,301051014153925468938705044,691528879160162994557824738441653329107112,769333011094992715640078029084789302378012449162172621,422945697694147730216885121006234499715526425672752480405863831851,301050276284162521898293548,31436548934595548846382,304685907117057158765910319,301050128710209930880227636,31436548886215157979449,2337507670653596726175056697658,308303683627880109984094524,1862084288445315304944275396928,11330150739547130123427868855918846459804260684,20446778557613037031151645507852628,93912721059145677806078975129896841722784281565525,37635303532075701672280,769333010381276287892577671272640631039612824830908761,28485141944798668757338,28485033816619727231323,28485069849815329577308,372358007833314454061357405,233349692371847553833802078,1257880076069948437562737531232,1257883702847082958498436782433,169497016508591091125112947243959064930,9817855003816565987181850761927012,7302192384999163925776390898784613,10385792165142178875053005404936550,10385851542738455350496855082735975,10385851610444499300870662751721832,1372100922538884014758730883033139303815529,9817716331555491848114816317954410,71786750255154611560057517348058437995,84415389889574636852173257515528231276,754365042076284584360031317098058789687048743283464557,769333010381080272619455394823204967326520338812279150,37635591797640520964463,1257893372925798622978890537329,19797543378680824523145540501346677,1677063053379229767276344786160185313630583,295005499630151183516178808,20447016291664914718522784333306234,2545513032424336043826134096251,11240882421880102739876326984731070272129341824,1911606724244071301171686971778,2386981745434693103950939199875,233349397223942375017847180,167501713824836281583560926003935975823,35273201455162630576529,3783299521305032704646066968981,11240882421880102918142112411926442781746010522,92816594901926233748376837300908494931560589302184,1372143465137357535049270347303480243132845,20852783340498275064686309718923695,2416735833167861145132461103536,769333011496433360445885659345307494083481352118606268,11240882421880103076599644447561114366391491008,301058835699517911549024705,29856974723800044444341829394274759,11374752235261509357580289939793427096294791629,20447046011898444968406301624441301,167502282059112893639397265965206870489,2179007819572727036320462281179,2347367664767910788708401322465,18499726687010459338112428028008932,167501713824836285716136063250355591656,251482399038386690698287593,1372146789181001714070885834844111449758186,304677791720838151037393387,232516856266313694080818651478479120589979037803092767177692650591827067705855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10384864448940958801844036294598216714975145037922495142102656391814642129248381856359011367604253582167247583760376082114292821493915816257693419897047033654815784500548679218809845914876169297604780915670814652227585055565171091893577752458886481139295930094304999913836439875203813752977161710007691990573541465903108431360040661485807586930124817456003396120607772000959287019156623519805747457521176339381977514940369552845668180057249550967269835307141933969570243928748147678169885118936462402044110088159679400144543418925343838368961878050307061632894061635738258797125140610357725260910195450273839805846534702986705973789983599179824736653136166717341074144608938704047060450295059964876269244302348436032606462544111970750972160696566956533044804386190096057072680409255327555733318208279005571612194482195175025748948535913642815283544776157038146569071005725539627101996058302458383459111537224528262417691657583456787636727810183309361835510398629925496291654798246732612107911790579851880187116982660047378682097115403821068359142202567558349401643311320918432285944154515480514149544634183085655890985799739496468595356542667524700253988881526830405347054294279130422670959803591257704782318663057181800788387181092394598090317164962318670444005480172141959405683697163823951018256912224597097322904601454291017912493909457307904992793638456946504132993423688392651384111956715938283609373870201089923843996991078839732915311001186783738492407533211713637864531532300435196231944157995555345592766619196940914770815688823967919417666100169219311823360627357748115683723006764149416756152029371338536466310418564479443007186291064115235345225914215744074461746075853561577388782205559436847755114888039500484352383256103237822684685529648973630668997302101204872284759298771086571545859108361239265085214660507041519577144281697650020464541484288342698711315017749485684314473808579832176673279738608270451741361120723914850075055807913067213698457972487409000679869494358878296612876357932582830293082922358058290980513562186284096463032096454346431240606306487695956758929574411528142301100542708414863873507419645539522571627276917689037643929094630203587797664481050124852043556996155481559115594258932302301033354488504160115406121567513620627092333415735404065650991529277876699817211715808995865800328922034732173773491391015847993817378871161053710325208972739745946779360486774682937513021681501843616286828022426950294521613545960115890434883507117428933055968097569012370391414845828944033103160550104574980023851001445500374467972451102314820611912535130049586873381656612725325324992122890878704596722491583166686076944274797866153648395057842867042381816514475859731553040036269969654891703741787657792434098903937347835962239016047096706656359786503321558947208101263500771004587580785314555079004881151889059867242455438608207872494049453058564063511634409642808364618690673125521472432010503761444430418621166286746814683849517415973208175292872618253449747865659353960781625435081360422925253529466977174669514476662787961102492090474728755125132041261958043887347769631747227917532971111767885219967676358442351333802196517023848092506883450222801837791082396411541670888735380105593006)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [85080409535711157093089782210996247191,304684285695426997520308890,769333010381096616143576078281471957088169644122217437,769333011139528844572705195679472110119532450398116855,51629064364375966359086899185669527372117837247764976347945983]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 21138047621944395249236021991289380730067029645033793762964355663743859177710186369971793784446642971028857268289201842194677869289408384550307520000594505931891227005642951397882795624067479692061865476836392821562604319799189892488584766740707576257421160935488131519361461410388712840552883744859566171707046234980203729917405346588650772290463671966498536084443221068383197937257140644974132860803224818799285572069328602238430855244500384323723692193225533983898437855352590304153379031580647452089469905888903946636423493440221031856197170214435690701498839976617342681288796092445184783933786137750687929591615574416218587828876236410369294484080893232263207284174953440289067761887792331043289362680801566823033525463334676257434396601554873984248524905017804651487724883657553759564939253249800704463820105484944494799128294919171036276198366189799706846109121465084811438005251642126509455526890372441107081978593283453633627701807002704901592930992441283110602942437339551039268106131880844935090681183084005476975050207147226996821199454738558192815310272881688694423568080104916517885976237042217471877286639030969709140158817454255264001476956660475523752989086025769358414545599127171721977404032333512046214373421273145117088930841793830805162025837672387792473499802200045671282620788895428698646272286339941971197650883914970639918586035208546171581502181225665971657087671580671922047039496544110187245298109261756346314801184500805498777300170095190192423777598642183615526150625355034464959015450758610793084185732658610900921694887149975726103635272024249995191914863646184660343852720281026420132053553918818623038140797273043208229619302625239963475132382935238473436490830590970334468940121836072417240598062274086374147190479842338106864079186777096340761144164768281005047146434197310126210282473748202627370671540209229875056212690948312616048579645441235926509872993247667762297608505284824904540190536603266730327790039905917355234677994132672432927925698994075765400469872961720671395063261563215779868468410503758215104592302789694864088162565033389926839116250371881067476529437825003300589346006704841083055524325383044925111520487482421334936438338898750560632401684576369974473530655031113643727541653174745420372783646516153806333991619899140780315648678642346548259066097931593138752095737674331781090518045289275971188683922159494744902489420849427605248836037389908424351198771610889975302760555596432488057042144411589964679445789237759871904087763566833816480148685550030899201436768549813869858374581818044172687755482571968336944566595234107150103173222917103451221556047389299399133537905416957796865667670833989749837138208363938255110375579100706334516659774361975835251263437728986763914723732094595635684030622859033788093896729391897624065112351324227062399938676677368276462662290141770670942765481726704320904439667247722)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3723878398533872721526152502304,304677643984648195789855783,3783299521305122776650426031145,304685908342165999782763562,2139403409131369572242070608941,297423793991242609478179887,769334107756373237118216663999721835141454514443558113,35049172524159187010596387496434917,1388519557940145578970261119952083029466345,279289906697023172663287019,3723869934872201469844639751411,20445897040322981142297881524444409,37634745028553745440006,11463955199436549434358149482749548841856703751,304677201388963802079698184,20690553710149556872764736872520971,304684285695398397062028556,304683104238998590265367821,20447006338578199199457620776066319,20447006338579084751259549891435793,20446996437478393301206022709714194,20447006338579084643173158834543891,304677791504603787411463445,304677791504669758109130006,304684285803537564677053719,304677201280877411022806297,304677791720802957804313882,304677791720868928501980443,304683989574640931406486814,304672478265841010664152351,304683103950763816067144992,304677200848459262921678114,470309334700003534215191846,494487851092296117709315367,4050844476149296837949458554153,304676020401002128203980075,2495963990221204586401663163694,2495909588263849697765580217647,2525702364132723188041224953137,167492788593891581610143321341747666227,20446580481160793674260655721815348,2495971250565208574474489044278,20446481443538175891130919001922871,20446778549149670543842735920913720,167501876331737394249972232504613412154,20690553708939302743422030115642684,167492788375999625224555473815600241981,20446937013937917985819254181993790,20445897040322981142297881524444480,167492788593944779068590849098107723073,493278925272831040371825986,473936112158996973576527171,493278925272839837538721092,20445897045159274788624350966848838,20445897045161045928371370997325129,167492788395852607838478297683556703563,152215023827184312238058231641702210892,9817805476541227246130353054195026,167492788593927851598178912880895860052,304684285695426984364350809,20446580465443134705774397824048474,454573966659204268369419611,1388519559238229671736987744260670655176032,1388519558426576753605313607984531914497382,301058836456188620181380455,30505942512520507894598563736067432,92085308729242467184102059408174470197680629226865,15254214270175963456093280316824948,1911609144161980080254408760693,3801447146244119927,3783299521305122719464814517625,17850550900183403722107629693607291,2495944644308713457998075141500,1524632498217169290331974388503337180470656,37192779834900304764291,37193086048884076977541,24015403044441435071495185175354758,37192851901291509456266,304676020401002128203980173,41525139148611636890140683335547620532725484332336447463680839876450852247,3109815400085126236027799707032,3644650234838872595242509933978,304686056600870283860909468,20446937044160768274245404761398685,37192779804093576879518,167500577900957335338344464355807337887,36749301304219056872867,304686056654939867936857509,167502931185425646504537008701171441063,304686056600870267754782120,304682367125941543480729002,167502525012278080958012851696688307628,51629064364376331868317033332475975801260399643723795558342061,297423793991242603572075950,167500091192453911735002110721810898351,304680742713457202197044657,28042438110187193474482,302259940063625287484906932,3050424504739119251528302042550,37191933081186291555768,276876482798848541182434746,304673216351803136152575419,5068986712477006456316367517444762369608024023892389325753545445383622,960894948707252044001811349909056373361694551634124243,167503011790108568450492992269615766999,22068380863841272622072378266525147,1372102919464081278265967438008479205432796,304683842829443041003970013,167498387232322817143723343493833465312,167502524962756852165948494314179272161,2109704938332592719011907378658,20446946931965341761959035894898148,249915310332793356762895686434809454056,304673659163717502418951657,308312834077754950122184171,301056327482821818400775662,6302376021042255706221154414169958723125122334245524905457,167501308008269858311204730348554821114,1372184010972784077945073178921418813742588,167498955278473650395595804986734157311]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4485302083799240003618026680662983862458492281729344559693754821179331017334285371891870881043948476054497377928954938481487145486341842964355607431135414251582445187597061344827472096895748666788219991234623589093924392393211421951061201217320271333953147653157780360578314284213374899434682494948041404581951522209637174941895556744168876070423395653887180205841098199573620197238475638391841496280705323740060836305164881624532882363593962439281932241717661276485096390431331706031364206248115222251229002846769164746791250678281555427592712233326563448707277795041134297669080693827170370879484270878717775991828118018452060140255387487870575399815725796903517769072785850745217466843099606476461598936643416126819168576474612167835630971592057053226006758279888956367873819085459189013920635652182937190026956905631955363858041508096539397906976572154338088305820361311518954123295064067656645462232781169961175294066074586655766038921376905693502213574095195483096340746938754165478964398950548806064297594133885763154371236598792538018667500840610694768724248841887961600646109380430985762545338334848396226714367499726480324614223897692501739773735611651800449070230698494931643955109437034493284942655551456703688099456245775475518233770603369710810616357342274184533390522606519664865496272281057380288407353007292092093381442409516578299128820961393303522760806079198350635207142276997095499312859274935220697815805910150974198221101099125369765872421513165019352995484748611456752254714169907667480659876813957692263523031557936038158411648602915776255820415960016739326643535783146104845801285321667654086533992654264795255184606748789007703625311825555686249840004755519328597852805048504331623149301262922321243591052826324706642521687524138795649412865236943540349847035673058412503303575027460756416592755238420821870161760755269319571938269290756900650706093682415739449433898734358851053968617007538098692167830079931181294077618820670974956342992986429118636842525527856212263112030296878226806310394650331394524765139255077217022213650908310718952935776481890074128007786468739989065021403721253668986772117260202923919367738070898084542158320754465579962566479811269525640617314534602546872211909399556916647021717852014876412351805635671526098019647770359200149367231085193736006132235787263968277863761522540169754116800424767593547270320342007848320556964916708448038876131550244589063702031002023118202868171751157993974547635737230522935108019045414141549349050094078715689204136590629251670544425595139086264684735139546239851546572567196100297767754569191056682324014746409149886482058270107789914107819656169488854775569771883281094915139521929835069722273790801754824009194227568107511839133523915690160192977698717901526723973991907841125456075833016184374764532233097032992437187111727482013108109784873647214218442957231594992338013581957142623726614689507139508967577253741972389492070708476397166129240533325421698953516844193956405510126167949602154284557030495300797589640161397148572258742025747742415000758294243707619578061351547995327719845056240952275572812453848218348386523733709505403282155288574621244411448875334392283304108761893883126604982412379659337355279184278217391749613669768541361548432343345685067689279581229159648006220305416677391470919411295424444029927182530853008210885782787307295167822221585871661983545857126617285573196129154529229626143253987790121348317422969931356581892558304678316180287839461982435539891874042966068463870979859356497376776801922804522708853)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [167502525368836248179966638643402382851,304680742713465998290066954,233350282811779697685077515,310731423965091317998460428,310731423965038532850392589,1372167393512941244866700444742311768268307,92084594936611407669754300720607396110539186118166,12489789425395050915569909139080707196960153113,2495988168737704952182074646047,422945295272964923257751319416190220560625556405479176439587970778,36750094003724708781787,11240904199287377775948009512116379781116075742,20447105376201260046775874960105183,167498955278473650396046228721145618147,18580935525779334989997342729707238,167502687340883179148816320986072620776,769334107756509377314645810034532733866984285050019721,93912854950729155246195659852104191916095986507683,93912720993786872639287238296654230758534799466404,769333010381080272619455394823204967362529343816310695,310731128745075738251665320,5709682301696273456530777796160423772669616045,2495973668416847975256652390318,686252138953209489827866299738574929010555783673085301040798998460,89890558366548670679558674615342541302249541902274,9024088066540957122386855097101314604945541220527190974405,167492788663287556631551859826796666822,35450766401045890240721729470561469506474087887285262845560752768112795605,4278463443333229590491154915287,159656058353748771398874629562103667165271269764439334944244185030929814653597353330745314,249136132532079669756627219718974705190239496275887255948443250298621970097198379962672150474879732822595033888919051737761980413,20447135133910161223914765077454847]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2934780240326198606910660834494063652668447549980354613755170616251084060802344978031808270642709324730583221537421572957099297114236031263361087829891606079731287572962710857327081983407633941539739847516211892201183299021727076419435754244225655217727315220084791426023086218853769002998296802182289849886644649709174809260098743199023018923323764864681176790402601316411524395827112927006684774164240680323952789138563129079658918351748590140161393606438125127709931238541191343996375504017815240924804415348066376493350416730814569950185660816808710156915036550849955780313023586776178496955282810366489725093678422252425970823823156160665361742043093216672761012142683375556266385009529876131537064573142740081575911333143281216570889518326930719144233932590338704407874818164434683987794804272455604793812321642348001759370228186513711530255812357014207117725254952015718968097849991513032786475608934153433271617861238798247442597545891020974862027951484809319528833718728910225730824277595610228911740480398286163181232413813131814693840289350800727974852914773124267061999192148964077515983689322273658404728835607998702906501555709062136814638142249131403693602116498413115228134670576388161756367464857648343784220975647861357809497352504633676980095530679362367320717078163891500637461757933355393310691335576460259385467222247709433373502735658391518542353974517352683559305872276995920124347839864392190248033206831354980033730136812203976888941098861686553946451906013581320260899268511560680023783358941769968902280549007268458054749052721877782314325427662616667867671344461884420619449697556301604745031782014989998026605587802460461793585555462454137962016560255957990903754194214250431220528445861666186289526654451099833335064785832039925423095107790047667258730028134019581020973215162243624420044734660468641402782559023324370085137920021788367768500489578298145331097058482716519814775119327342602823869064090935249396018558279214722064368368705567192913830470782479108663459061808325443561104282988342871578883661455140001389363850582015185120882976158950420770193458708871843412160631755896236893463027547290209202146543595069589425916569416058147674058588727500097279890090129921121398242816450285079222595808472761858718230294753907395601042099513451001681562798045655903028674966422952710006206966698762154667741946478251206853332287229018397294341181287873388721223504720707488004567025571062635757263271135258907285185419091873455591559102655931718792969336400266460157136383946012120287606267456375885895511349050344091653224507287837773173865152893418281150775249000933777147415589316346346510467161095455320357580675862038356214366109427171826394173679714971852736138087251474906642038672208235375603871555787790131904103436762080761747984447703761217638050931138130843418452152609203388871273922551030624817336612863441777475829180712595443352162609802171434552832468729309458909552330942667856720511063070531895328472611554016306895717260376801163102315836724609859829941365509446)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [167501876391119825049530846314486964537,167500334551658594612198064885856084283,2495908375795660717226729021757,93912720993784213453128922735957045076337691500862,6302376021042255706221154414169958724896009765321641861439,422945295273066698578913137903673445878738232544530278602006372673,422945295272970910665253137059643193763940912278421874944985309506,51629064364385467368625733663031107928628218305601765383643459,1911606726310358863195545313606,3855695318697814446575693727082432398019494511736250795971538663973205,20446847888295881019252532732895574,20446937044165047540515360120119639,37193086011485380813147,310731128763021970531819870,310731128745075742011335008,20447085572787851661426116326203746,2268180606174235228270086070627,769333010381080272619455424547071177777147764660281700,769333010381080272619455424547071177777174152939348325,769333010381080272619455424547071178389742867098935654,769333010381080272619455394823202310689102554447978855,769333010381080272619455394823209689386732042563658088,769333010381080272619455394823209689386732042563920233,769333010381080272619455394823201867913166407128949099,9367382078782693782558836485367236801456123152100159168876,460792905114302066307579673071903398389137403545605194217685557613,54642195880826711178020009718193920219530800673426194561376622,579269233241428901342737454218691983413124359485753814955235778928,54642195880826711178020009718193920219530800673426196709024113,232516635329511253221510897914353070846076572982578438828282261432397342482802,11463955199436549434355726760971620187465097598,304684285695426984364351872,284126052769405849864479106,167498955308184211338444900796376949127,304682365432403356508791176,3464767858876300305800795847111887063894008917037772275306828758262176,93912720993784212966242116045355329992180247077329,93912720993789531095278808128400038372655360156115,167501308325224821214544340927754674646,11463955199437279749667565989506975593370264023,12283180409972765139178936553787569864416469748096089431267632370402234306673505011898275274039783,2608817509916844179592339153881841545505798004208339639920242119974757595221893611,183033651262115912723294840837633832611647079695176198105609150092763538311164967409983999]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 833935155882287492638514674272038597770797611120293239121150825240496791779864500588686030132732730601736323792377763330293033433148523205381069044987192515763529438303427251044889428956979083938362803321964397432007096389593619050399271579182490825404803031307669140741617279789939459816136603620361687321990213680261736727278504302703182945070997722750249590644200730089029863194427229371319904466787963624498909542102870844325555757239976348518723910480151714518274467520657269828354557828913402668180027095886583633086562831129887344833227488908137503618393486164429525588059394994050424426339504545374800616893390317420603376231043113181309652232550270328730187744916100002989495582369409546183752476596989987807764081291475815961045137986716697562246412624010473208354928346993679617827893178491704799018308381690549385205957225874898695283142340632763729884716817750859694272578586128022225021459628639005367788249922238219747648214443282077732035773059495232235518059470696930516515656017469425076796665831460188414833265406530292218536417205740398018756614304221900814104217311112030494540668037908743158834927606920454183423362809546925905308101663184142065467447536443355247970399008872444127120668097974477617216446587456024532961977702999501636469464603535812510994264124592689081357748984245844557423757148207405921726941659688057816506163046585427253320942733621368443568846807879957940229645532806000687090111886832342063541973647544877869317654643883574053209636377151558290050787708182632929206558246689356017224866371431944891916773670118686570074539695448312669118225662458926624705176856063953817834798387097072609580074040675493917891572299233468719051152139959703142571625779088310449093303027459173299010420215447832952319412504623527548552451783089797000953318437717686083373760864372718233908173427825352335308392163972870819045189766662512413748640821255661926439395061615294569012014306218289378248508800514319731611126560282774499458896978475694871218760141462777869450106485184348794370537203316187175747944143609043476859035228170872761655366955890569672974885137078746849775512410562334112869737317721625204710825577665740121129199086131199107392696607682772685734027905775483784422391590991773560461792996768311912906556965712275470637143941273088918380812712592097528212734764390401468169927497176662297622048664086852567061288850504883571583305976151319437315907388253987096771995391151565812369407474742617492441801817279636663508643160191447130739312649297460261782796636238843861758572329613374300382242011193112500678850334094404406715219333948496777006026833737835556271126775541088479863827594355294673654291637906889106250496181969082455850777996904222593221491159305860552738877368632798831015211776995051256325909560492464526844705278286685687636129764081513553590697141664501684114356603800725978263475118625174332388543910823592473199877422078139200737111095758863676508616897073111288643685974115589801361020077430905566167634689837667207769)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1399408593681219413373501801876412842681243]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 412 s9 8704 (Replay.Compact.unpack 412 8704 6874111130509337709156549425308391361234259462276194007204569343121062112776164783010529762048626325594560249554256140462202113975739702063944904985514676390468351162549473914632813852977915212575258986895960817334051112651856687970307007076276153703778037006210754532009359020790690680543953469766578491948348635178597388966140385217310740149952368002775201119823445368105651789715855797060981486612992248334163348425504398708841401921025679291321069501171154447891706588471477609493436891836862425665927381065191062233221177832525231483459212242013868647923868738406771437064043462050812202334302881158731860821180015332973389789610006783417178496340461445064445480358648275903703260357909013988640039415781446167309420615589295241933777176082882373692099688552299958705720228093718113758989547112614959819054078816438788454923610167929152921034201237318676703785423162875739131466076320531112747355898802866909957760899555719780252476788627956785980940386164038078079533252770043743434866744717662136751487352932370702418299084316735314470327387459669965857892471944180364955495049481497920169949163297013155596244425439105112930744147444339357747168573893691956183587337530134356699002378397943163837329549071624805104845765077237483904128667900179800218171804400214482581816074759274069584789593148370276943905381253169985912816819718036737814159849328041837549256999109344472826562048637934032763200085856347120731967682197198097817756769474005147024795458861588356951409942299015952282691283252169050886972906981073623262276632621281880115521425180825576024684342191174234191851192063832154597291179325399256350515033469070417983524249063000542945447367734623904393575491691584166404155067465537154435244601783948157468351684764702335160234949984751796978644796216407744540380443453834865604476290759734448724119271012525144560222283065613015528407184763734246430320588034105459133765287745102396807443951645695084800161337645422504003431172823403273924055637221519073575008331206643159957334891334519215706289336758796228732967927932641703712048624933286052972354917105138772046120878791166443705784111749144830380312542146854262485065984623432703555379040181845897625907760010045281484245382940608398101241178959844622598774810050340323876)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 238821184078924599728278056713739859006654628780183063730470495813525984772096 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 9115
  rw [show get s10 9115 = 238821184078924599728278056713739859006654628780183063730470495813525984772096 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (238821184078924599728278056713739859006654628780183063730470495813525984772096 : Nat).testBit i → i=41 ∨ i=44 ∨ i=113 ∨ i=124 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=224 ∨ i=252 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (238821184078924599728278056713739859006654628780183063730470495813525984772096 : Nat) < 2^k := lt_of_lt_of_le (show (238821184078924599728278056713739859006654628780183063730470495813525984772096 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (238821184078924599728278056713739859006654628780183063730470495813525984772096 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=113 ∨ i.val=124 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=224 ∨ i.val=252 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
