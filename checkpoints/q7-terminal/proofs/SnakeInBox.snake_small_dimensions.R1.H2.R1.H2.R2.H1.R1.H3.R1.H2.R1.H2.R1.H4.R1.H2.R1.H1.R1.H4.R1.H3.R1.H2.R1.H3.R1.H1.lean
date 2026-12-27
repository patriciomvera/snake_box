import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 39033266823171) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 7379454317793297612932)) (.fork (leaf 41232558546947) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (leaf 1155085) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797)))) (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252833928) (leaf 14844816416771)))) (.fork (.fork (leaf 82814444134824463330082835) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 99516339626131) (.fork (leaf 117108525670547) (leaf 117110136283283))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015)))) (.fork (.fork (leaf 17044108140563) (.fork (leaf 47830836387863) (leaf 100615985488019))) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 1269787) (leaf 32437673615379)))) (.fork (.fork (leaf 50031738740763) (leaf 87421711769747)) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611))))) (.fork (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (leaf 8043618172539877081226) (.fork (leaf 1286173) (leaf 86322065875085))) (.fork (leaf 121506572181645) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 52229017165847) (leaf 52231030448159))) (.fork (leaf 52228882915351) (.fork (leaf 52231030431767) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 18144022437905)))) (.fork (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 123705863938193))) (.fork (leaf 1335331) (.fork (leaf 23641983311875) (leaf 23642117529603)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (.fork (leaf 98417499201667) (leaf 8338730055520019054755)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (leaf 29140078338083) (.fork (leaf 55528894275619) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 99517413499043))) (.fork (leaf 125905692565667) (.fork (leaf 125906229436579) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412526037914533249156)))) (.fork (.fork (leaf 1368103) (.fork (leaf 56627600613411) (leaf 100617059360931))) (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 32438613270563))) (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129204227498147)))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307602444))) (.fork (leaf 97318390292621) (.fork (leaf 103915460059301) (leaf 95119232770189)))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130304812884133)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 8707709976289488486564)))) (.fork (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (leaf 61026049810471) (.fork (leaf 97318524477583) (leaf 1450033))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 26941189365777)) (.fork (leaf 26941189333009) (.fork (leaf 26941055115281) (leaf 132503030849709)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (leaf 63225475784723) (.fork (leaf 63225878437923) (leaf 63225878437907)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)))) (.fork (.fork (leaf 101716973625493) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))))) (.fork (.fork (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (leaf 1515577) (.fork (leaf 31339638497305) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 136901614297269) (.fork (leaf 9150449853405299277976) (leaf 1531963)))) (.fork (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860085) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 95507501207548606221221916) (leaf 103916399665325)))) (.fork (.fork (leaf 103916399665309) (.fork (leaf 103916399599773) (leaf 139100906021021))) (.fork (leaf 103915996946589) (.fork (leaf 1564735) (leaf 34638576082975)))))) (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (leaf 105015911243935) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (leaf 140200551833759) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 125908377182341)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134)))) (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042)))))) (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 13758980235)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 51132458688581) (leaf 59929625469003))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 44535388905489) (leaf 101553901350691461298487312))) (.fork (leaf 132506252353737) (.fork (leaf 132506252353681) (leaf 1728595)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 51132995510293))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 121510330785989) (leaf 119311307415701)))) (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 52232775721031) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 123709622493385) (.fork (leaf 51133398278219) (leaf 51133398212635)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725718605853)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890977949) (leaf 121510733455517)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (leaf 140202699612319) (.fork (leaf 1843297) (leaf 141302345474209)))))) (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 8302034753247350751392)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (leaf 63228831621155) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930162520101)) (.fork (leaf 59930162274341) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 125909316706469))) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 61029808136231)))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 135805324288199)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 57731273498665) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 132506789388489))) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 130307900137643)))))) (.fork (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 68726792478821) (leaf 68726792478765)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (leaf 9298240007368016167116) (.fork (leaf 1957999) (leaf 69826438324271))) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 9372022478413690945710) (.fork (leaf 141303419363565) (leaf 141303419347177)))) (.fork (.fork (leaf 141303419347153) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))))) (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 134706483732693)))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 136905775538359) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (.fork (leaf 69827243696187) (leaf 67627683373115))) (.fork (leaf 139105067229371) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)))) (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023808609)))) (.fork (.fork (leaf 141304358904033) (.fork (leaf 141304224686305) (leaf 141303956250849))) (.fork (leaf 9482770506747171700928) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (leaf 3547567) (.fork (leaf 3178765) (leaf 3457297)))))) (.fork (.fork (.fork (.fork (leaf 3358995) (leaf 3408153)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3457321)))) (.fork (.fork (leaf 3326251) (.fork (leaf 3391789) (leaf 3457325))) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))))) (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3178813)))) (.fork (.fork (leaf 3195197) (.fork (leaf 3350935) (leaf 3547567))) (.fork (leaf 3227973) (.fork (leaf 3162439) (leaf 3211591)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3490121) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3211601))))) (.fork (.fork (.fork (leaf 3391829) (leaf 3490133)) (.fork (leaf 3490135) (.fork (leaf 3178841) (leaf 3178845)))) (.fork (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3318163))) (.fork (leaf 3514795) (.fork (leaf 3309923) (leaf 3391845)))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457383)) (.fork (leaf 3178861) (.fork (leaf 3309933) (leaf 3211631)))) (.fork (.fork (leaf 3309935) (.fork (leaf 3482023) (leaf 3359091))) (.fork (leaf 3391859) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 67))) (.fork (leaf 195) (.fork (leaf 12885426183) (leaf 12886007872))))) (.fork (.fork (.fork (leaf 12483387450) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 15301959780) (leaf 16644137080)))) (.fork (.fork (leaf 17046790270) (.fork (leaf 105562780467216) (leaf 105563317338136))) (.fork (leaf 105563719991326) (.fork (leaf 105564659515436) (leaf 105564793733166)))))) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 125356405981236)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 139650057355316)))) (.fork (.fork (leaf 105565599039546) (.fork (leaf 131953878499386) (leaf 138550948364346))) (.fork (leaf 139650460008506) (.fork (leaf 12885549120) (leaf 13893107776))))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 125357211287616)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 139650862661696) (.fork (leaf 125358553464916) (leaf 139652204838996))) (.fork (leaf 136354743648356) (.fork (leaf 139653278580836) (leaf 136355548954736)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨(m.sepC 5 (by decide)),⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [15, 30, 46] (by decide))⟩⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 23, 5] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 5, 53] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 39 0 [37, 35, 7] (by decide)),(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 44 0 [45, 40, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [50, 56, 16] (by decide)),⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 0 [53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 29 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 29 1 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 48 4 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 50 3 (by decide))⟩,⟨(m.bitC 53 0 (by decide)),⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩,⟨(m.bitC 56 1 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 31 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81367350284298,327691245096972,327692318838798,362876690927631,433245435105296,362878838411281,433247582588946,433251877556243,59379265671189,464033908625431,464035519238168,94567933251609,94568470122522,367281180872731,376077273894940,376077810765853,393669996810270,62015180833,62015639586,230917039886373,178140479787046,477242008440872,477242006474795,512426378563628,398961164933269543421546542,58794086447,55033827376,63089512497,63086891058,204529834561589,239718501879862,486039175204919,521223547293752,450852653797433,521227842523194,486039173369915,25503961152,29798928450,208931102888003,208930563919940,204533593116741,204533591281734,486042931925063,244119770468425,244119231500362,543221297156171,244120844341324,239722258862157,521231599505486,552017925083215,31410196562,33021464660,31946543190,31945494615,33019236441,26576785498,22281818203,3664450022650534889795930886236,66311589981,67385331806,65774129247,65773604960,65772556385,67385397346,66311000163,66310475876,66309427301,67384741990,67384217703,67383169128,60941766761,56645750890,302267762492004626020765803,274910391472236,266113224183917,266113223659630,266113222611055,274909317206128,274909316681841,274909315633266,257308539654260,547622563254389,538822176313463,538822175264888,538817880297593,279308438048890,266113761120379,266113760596092,279307900653693,279307900129406,547623100190847,560817239724160,543220758712449,543216463745154,279309511921795,274910928015492,274910927491205,274910926442630,279308972953735,270504289996936,556420267085961,560818314645642,560818313597067,552017925607564,552013630640269,379611858025047785011482770,295012731564574974149791892,311907879299243541086212249,23909610725211147210906,2416152732,10469216413,38390698145,40538181795,44833149093,11543089321,37853958315,38390829229,41612054703,45907022001,129756600832178,116561923903667,116561923379380,129756063436981,129756062912694,402469848453303,411265941475512,398071264547001,398071264022714,411266478346427,402469311058108,402469310533821,411265404080318,411265403556031,391706724319651455163306176,31289353326164871090369,33650536567599693697218,191337842970821,200133935993030,186939257491655,472847183614152,481643276636361,468448598134986,472846644646092,481642737668301,226526510551246,235322603573455,222127925072080,226525971583185,508035851194578,516831944216787,503637265715412,2476167837747515523381427867866,110874169563,3050428136091370625695794991324,111947714785,111947911395,110876397796,3733767402735228284338795843813,473913975381508598435877096,2476177510334555939557612818665,494455678061052546466844907,113021456622,3050424500902124420003460845809,291386101679666085457367287,102823137529,102286266618,113023684859,297423793991242605182685438,28042366043830084112640,232141651959884456358908161,478750269027835068952154370,3819501137640591620,232141651671449567822745862,272040926715923665818489095,232141651671449569433620745,27747218134252147839244,3783299521305122794240196153613,470287788290532664729211153,67797605706495997883648211980384342294,302266581756288517379789079,461828407236833154376339738,111948763420,25475914766627096899847914416869666,3050424501049752422387882791203,111950074148,102284038437,3773381483992414502928971338022,284125610047548079492993324,3723878399419406515654096589101,2079960525695456527984223686960,302259054529800367040696625,302259202175839138057359668,114094805301,3763492480381408740881655828790,302266581756288516842918199,2476152119350389026202514788666,24989077542822864908519858592583995,70456386216624323759461067773664432447,372358007887384040822149441,30992789678531565930422283925426498,479948568225676996370370886,24989077512599129068293976579412295,479958604479581744309408073,70457359891139638563532955323616923981,115168022862,3763624253738522702411986768207,116242682192,3773381483992360453135567294801,308312981777792938081489235,302259497341767518455140692,303466651661380148934578525,3723877189608053071699988222302,101209379167,3723878398533908723922275438945,3723878398533908688737902825827,3763492480676610742045980365157,2436495720376259463445486866790,115169988967,84567298408,22717170333583424789525594731221353,32027223089113253712235,111947452780,257527913670278155382722927,257527470516024240295743856,114094018930,302259497341767517918794099,2476107384224474260752938897780,302259202175810550217937270,24015571418791378817272311907094904,24015403004543193405155310282772857,3723878399419406482655862362490,13203369744852706074891194406604502892131127677,116241764734,163514598081719703039442622885966909825,305893801864919384413311363,34831632655246777520517,3050424501049698372594478256519,111949287816,2466271563903663596975080739209,1246944813012393125806699218289617168830864,2347400303698572666690706477458,489630011036498777707057564,3723878399124258614864468775327,70456386216624325530816945786311741859,9317956058027188911068416241286539404453251273538647953831,32470161148251430588841,454574999821002989960434092,3763492480381354750475570647469,277154422952952319776017004200585204146,84416120135592052156078966266611765683,297423793991242611088888244,28337117550869238256054,2476109802223759500190170059191,3773371812585659403318149386684,23909772878986988360125,32321614270791040504255,3783299521305050712447506158016,1399390646182648963881408310904562674504129,3763492480676610709047746138562,470287197922664710911758788,459410703171527897864081862,276872350151616307126079946,680637185043761743939122031412482794525131,30506011840789780536690616122511820,3773396000105323967916474634701,2416724952245188739340851319247,232141208409159846461411792,282920816586847321784848849,2515783127635229254868411617746,278084522940520851268702675,2387030109256474025168583266772,32174472690159508328917,34535655966782998516182,33945143970446965805527,34535439789602838221272,34535655966783267246553,27451890065298370400730,29517817271173190390235,31583672463447323906524,36159672105764133966303,302259202175839138057458144,442483380261475680100225505,324003336069812544786797026,423138205676134613663027683,272040779628476411782599140,308303831273901288814711269,406215605402765844655116774,372364058473490014717514215,379621450313938522672108008,253902021276796855387787753,297422908529495076428681706,19554540751508868847492566442054134,1257898213499503969488221245943,1267801729533547841065361478136,3723878398533908715125376586233,30911660032861337989466484223644154,35049271596843900279592537636475387,493256788495342665231176188,488421675800973269150011901,4090253029095270880087980478975]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 244020590907085941997284344733013694804770886032993237232169188015685647327078164797093562360708077242340557735435137480293333739737909194280884140044970600307285641297096149060488334948561408550179321592714062153602456329213917995118049440752534747805855177623185346574052887107612170982394556346474968514336086092303613696405769703309688965495080853702828098758832738564174975846371648627172639844872317883239376013789359731996209200719296097927112927895288718332586861678854048886432565954894500480697321704437956982653203809072065626418161047018547868903787076321280195370530101640679959136462786026148129092209179959925306330072228088974114535232652280355606349781813950493481648327802859724341849981135264695149703208431403463448988217580975255540056745101470527637328271138012704497117500691808810041236644175867446068719283054504686465000785191086846191960205780933471544127849245221649223864322261407183566039600055173298644811571741784318399037137596022872506473394331853164225305953333109473454492230449310893322539335757994521380776783170209463323806437048905561710494583880374349689657549520760009475197552510885925360209129715185990901321139529908984810805702445118148091915476712935061206727246122028304310987469468198155365256978761975520567067353348593610088194388074830283282928589798479368249432316842525782177793694252336920202397931232997931129814172304532333750023010556838135859505611403414704156491641239167971967495927753903837322612751757575342966416959440039709021800719171046395738375287402064499117953031789054314694028279034864955532933628507677831471130243379707181437021115978285371118324713181378535724429118258058938965838853099448111228235352122570627033880711720805826467690418344603064894496568716433896761667124142252354197466029869966403158884270803647751620080106828204471623077265041273156681037420676499257429366760736246996438018265701863385184483150451673836030959920523878592202547316653100737510770937598551938489993518318425406609268180459424230730479412456279752379828648031162121569815922110409581972248258696346858320576246162087984500386951926121917592790633097058424909404188124635231772160500390042746920534088697706443496770173296704653424930278187486298808171200022329972146848842853681533571679175386798879652627233019683190896887307963268607322030468470907590750696671518419354375354322889449495464715328712680190595706571401835035131358668125748490978455320339977366056213236695193635249919023637943484311407069886514225675846538641818384897499090459178815964854792095706885225065206094661506221350004400634903882435233904966938282102620944917482625506679292468595665077540348110345479396385043978999838453451544185448593679121205024303374886017097359493205594226226848556409852990103964309710073245979131955446474414262025983028109629490027988399259938388070666745603128834386842811107648068560865267324190444190151956519884941244216413805797382289395029150141392579223474240283949406497227333076950055076080785341959285237889847392753162150152887862996584889634904173072904293513516652960016939140878986865142171637878097690309418163263003154911193648090986579791458355491379930578854029852575981178273076145213301359795336026816037105910699036023954338016863644929538015379671247567837035452525433005050242610195160386447110539941742650167890226177544200585564596843319386537418728656066475803012227656932584025950966545314853007239634667605943345401514446049828151979904718807235632334528077719925531653151029384182828308036844497096642327124812544007766324896839762456752546352696392185563174422993467034777906776095517814964216739200027705775071528772758833908507844331110095323752476986818479569122413426496627860382893825506156924620819943185254610874175680135270375242755274651725562256671536011641794604776648262178226024612831610553855642378322987095017923193945883002684981311431020096835686458141501481572119978100535615186693953341428428289437469349107118565722640937147031214721884947266986291598408943799257913485517621295856541250487330716178445289184787101135089361302284674291701154034447355551272162791730254755469942118152487337218975330030451591218921753305942326271164710434775950979931435742703948499872739812637409764809127574014676621368134829553198137367037257260139971327206071469461468561458986374392926312711751416677378)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4090301396164705704361229619713,4209138803052015969734732485123,4248735956100614165207198208517,4248752881947676631531862561287,4129915477421837873158001594889,105505526282,475112864947218479671546380,475123491568991181428036110,106579530255,489630601404366731524510225,282920816586847326348251666,282920816586847324200768019,282920816586847320442671636,282920816586847328495735317,282920816586847330643218967,2317699420803901034147696611864,2317687329479453365614562578970,2456355958758781312716815471131,34536232493511633539612,30255578934535570723357,34682797512225863111198,28337333750042583896609,28337333719256258318884,32470161148247404024358,295012731564541987458781739,295012731618624756815860270,2416739461273719756116578144820,162184964378319168934655794120283394618,2387034944959824541287104647740,30831778316589461103425851427263040,2387034944959824541282809680454,232141208373131048906035783,2545499734240176183113789084237,2327559413147255506863868875345,264782796933714012697236051,295012731564508993519981143,2179001772729533281170834887258,277154422952952319775224271699651990110,24015403004543045831202720606360164,28337567983399742739060,36306615475246240862838,286549955535177423356170872,3109858921414632362678089486970,2287986436843855914930518725243,380168002392596665094567311982422365111180523290694275,295011108088942715088802436,37045314008291889779334,291386101481450518387626633,291386101679666081696846475,295012731672674566862410380,2416724951802412882353000190606,2337507670653596706381431476880,2387034943336042406934912078493,1350403942564537833399225782042702287475359,276876482852898336196399776,259945322155253498645156513,302259054529806964110561954,15578742729772703643040896451089065,36455018197933184127660,297428959638095568348844722,302259054529800367040795321,19554590224376052361844830953804482,3109856503562993133419739550403,236611995357477056886497674344738230980,308303683537808117436682949,2228552017806835285577062617818,28042438110221288936156,1862070986719092325309359887074,33208084954392925541092,264782796933714014039347945,2436561009897618968197820125934,276876482852898333780480751,3050356800613450082206221505275,3050424501049698372593137062653,3050424501049698372587767829249,18243686561005654557808087485114705637470835462,257529537037775644066321161,27599482034482358162191,257528946742000473762337553,303470489268775985860317971,135596834322724938003780128137981989652,232136189759849295519191831,36749337333015270101785,44214974365898902536844484252674918008472383722273,2416735833167915194939288621858,2476164203737996141722784830244,275661652363574724636480294,295010370201167567222084392,2337449635720280714297320444717,33797732162838648165170,696982703574227492932243028544802441138995,357850307612056555664675637,3723878398533872664338930373431,20609315192253433193377055350199097,459410703171492704633393979,264782501767774641478079293,2268154009510857614275298366271,24015373314535170207209913720804162,3723878398533602450560311923527,2387025270896468041701338911562,2317695794468947829082900403022,33797822254624552358739,295005647150023189973275477,162184396411408589521477366148541584215,22717170368644487329768272528839513,37634727000954654069598,924931777783629687219590047155542843048823326352020339,22717170333583424771511195684868985,247857539806734889492550524,2386996253282290156061313078143,3882326258719940343936451810177,3050406367162404153155515978626,307104350277216629134726020,307104351286161486278300549,232137076789023220387845000,2387032527107716926675613651851,35569556421802632582028,1901671767873459075158502282125,19960278086147424687383575307228046,459410703171512495842431887,276876482798848542256010128,20041358196074371364461795717682065,272040630973543352835117970,459410703171527889005482901,302264662988605082016060310,264782796915679820830970775,454574999820965605759783832,411053227052551430178739099,1267801730861713414372449489820,2931588307957733810748174930845,2416735833905839001066553906078,3525804362961725590651708674975,3050430545678850488933465330592,1881896165367509749794790806433,3050387024349236258299932611490,146230658279095909411972789887901373347,4090256657200985375872209490854,8600633083084024112648552952435623,10304702164989264179202262459257768,20284578701906152033814639065142185,33832327020622881016240913838642090,10385792185693475230774514389128107,10385831803403870788840456084296620,9087618921352024811390322480583597,1197921552703522932728223795431397799236526,277154422972770233947747054236986676143,1248192555934793988723529972610682611881254232887858096,276871612173769171545461681,2416744297419774144188359545778,2268132247813176961412035646387,2416735833167915199338140570548,3109858921414614328486222697398,696982703574088819461061451322748981089207,2268180609716298340578940163000,16552347919230330174861205494043577,253902993706008952314042989545632240571,430393531643407235837727677,19797890041790804217986280237175744,4169562199379942833079845458881,296213834703536110908838852,155537363669712743397447774189347935174,285340734711847580704871369,3050356800170584100455439963082,232140323776226382017631180,17201464286141474253042658635289550,302259054493771569484633039,2387033729982698209564119110608,2387033728949644492846276318161,163513705120849009428325977458597368786,155536227854774942888634960038787552212,275666374730057602871628758,299841940706251253621756888,2387033729982662174168150741978,232139437827973541247882204,1901701993380420958878332621789,163512407106055497606972960848680129502,2179039251643496560531780015071,308312981777786339131888608,291385954105731089848112099,225993748123297664182642430146966754283,3050356800613450073411470660589,3050424501049698372592063321071,301050276284162521898816496,4129870738606141918802099344369,3842681952546502449131768648691,2079960525695456534581293454325,257528946850100063522165751,2228539928253725423486414689273,291384329783294536016401404,2179001772729515266772325405693,302259202175839142352950270,149553728268558197913640686819848754175]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2295828516517687556828277959753422889910305856153370995274056896417620456689947391601949994301814994194332869862755726523948193250386127446656777816550053481488464430249101422139841324643677836978003741414952672861470299023866749109687077450741019488731300413445826392552666488241517187212629877757476065604104700664076084563466357311284553628522330816028111679371911755380324908339970703907456694239126566190034780627488795443623253892943179762733061379808794608928685976736527127725645677833260602618130424158894823612507513530336457861152636933795501497379505954623229191091580106654316861969923147491129635625434062045432252577521002714889078371650223805818523655831348151787609096401632551385544121971319038143480991979409862845220264317583479313079563966289591642554779756699406932253081496527597070590363782315905564950796188407710253040828079369340349196711071174939038641829974850249504462270317922792742771196160620845808643468603366614623956051848059000204701782061296683271810937118890038515854663691231121872336737973748964164277637675085224828635263214950677746650703850811963221232797864953726378874466712693716143572296714594290421393782021376030201806583999792856659667029779431651352729908586535334865867288573773194713370190818017065624306745782370989815498279280276333980632381187365691055365343495170543234574051243507883732730469505988499079600236613102194480603726292738689872677449168869096493533648244259457593902009827323093976045713862081709816600234627759573321706175231162787881176828120340201013448887469755228552265541043651894138849602930686062342938170041524491210436636013887217423902243059698951853461788219620532816532238875304540429127752862329035007254651025116657720230430793832295924541480911088881334722923975894942899181514420726117584031746426472666156410704273166319263651169109909705546374184700675540145196791028994429088533763242113124769663998593716257027105816203077148903280191552316143470999081256648489937693928967221694283202351572108552712121049189474114510489392743497412905488696025479881289652482852256734337665557965141631273225755208151295514772749067947806013240988798211880998668896981937259550200609052458484836142928855438113015765665341115502284860245238616515263552855322131228020192213028922789525742767922948317088545843572425221586896719075767597020685744940736342318658264194990364672430906117101739929974795049831218446772194446257690117271657087634813719175470579478387933024801221096338563488292019254742787495898921168428333976656932270984228024833099711099482275007377622378293144799764960139725473306707929706830242700118470544311026542069921506459871147715467422160302245507728962631472361728977310616781420808634688018430184619545579792441792456599394534138664623297776694101059211929802329566446849847485026144188113444898503209456762452671354458799441131836663646878949753992035094551934532392270632145247147198139002907929263315330486483683487416369877128111678774566873310773582248359050116771665574911947310657747815497821916256789178767370338163704700367894395680864389939868897151781666235870145679436946927543264597052744729143480574830301852221741456809128150176628036990845833685960799647750042315507457007711097933107108751562527386242797919722818276213626495737392752779139798671060583247901272997179154090233143824055943330762249963377133323051848775777328188402031915542306707832934984685220427996564946779657426506726178949593477587318875294088254139311144186515628696931229653898364157620626245326368244018978928955252397080339279182173724046347885748994119730713675883144152155967486449860182140375735534668375759873400352509974297069692752108280196398408680627667453077537904812431404191988298550926692086097438305453692945327943372428322016874168245653431888145740995163328569716833175974801649944148266227105995829867345621969420658)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2179039251643928925887216882688,17850382531872038398223483368838147,3109815400085126236027799540740,257529536695491077269885961,310731275904626793197343754,155538175223607765171518508151464793100,3783299521305104727055732282382,284124281611710407660213264,1045415228786829455761797949068030960079889,3922026173857911161597739406355,4011157856686458541390476350484,3852701531657929866203388449813,3892315612915062035000160424982,3931929687973079256753804284951,574732235051562886906487829796541768795130954147632154,1045417887567339584087673761923824240170011,127614975214273275823576868114226680864,1045417888541014099398050326985730058032161,8564166793420803048093654938728425091928101922,232140471368281353145553957,8564177683784798918624673400602329491743904807,30505942512520507732433790361703464,8564145010695967387958122796378375657061815339,2416724952245188803124070224940,25475914804108372118465889325880367,2179031998088632935745348801584,297428959638095574791590964,37635645818847963878454,1881890116753464543982989546552,257527913670236370182444091,3931929687973529689284308767813,299841940706057737695695943,299841940201654579430200393,1045473723094946712553538922791255473656906,162181394238416001906830512773964764237,3525793483219698919139366245455,36749301304219057394772,310730685608816434491692130,4107678717906162788,24015472387221949565587707439223909,2831152788084158062348277229724559102096467049883610898116048376619878803042407530,18256070345282983143754966650328178,31436548886215157978228,2337507670653596726175056696437,308303683627880109984093302,1248215940095051657335478030690127781386894068532057207,160191122354913103394714178018261079162,3783299521305122723869572928636,10750244244124115613556375569443665707565847678,8564145012689565923378682229689880355033715848,3763492480381156550302202991753,72450228210301701258760147431847203982,2228560484715655949160620004495,9220415135855777749669430827325092412269382716045643682971,2228552017807249618943146267805,17282514679471704537041802536948930,89162127092199145417986598714728635054750955607301,2179001773910124906287098074396,6302328130921934438696458901779280645532396736835061323070,6302328130921934438696458901779280645532396736833182274881,86237161112370506679328561574992763081098734146899,51628672048512486921817734181746351415932447610240126017639832,1308852418787473703075828183792293590062111551673500741436725831151309476905242349828533828719606153976651930185316275272275755996671]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3315774954455509390207619878220276493586280110380074124750868896446825043867614832150881806875622085878685734496816123110888990067031958803950801708144046547262796003555761595094325985366921274592448121863064979404956776993936707038814345346311779516631516816754103709302575270462874718726941457297192873477607265761441665511325458709048903489083321968346902911303085938988360300697527036581046221629366328238575163326600085303511133015742652908585718425268716531371373264332521372586192340214709858616902134479910536913041912723270440935588102752443977593751667952731221345967433529271237788936867202617797341597922070245387312106670814933350576489634910649115595932154451921815934540563976159123094673188519889940377263719635275817578785890138555482520482049436292455501261104748577696749397470237160020832247323198017356176728323104936485074185603881316007940501504310087216786343388241313207438096318165802056590594906818581564904271591613016419523358604562425478221904611652652516328617669330607605673411228550416343079846416519668950924457758678801646779674137322244622807820145414177331245898583250738674474825567573834584343006738247111065194780727536568296916521748469461891527516476566398371736667433800141259422618335135879075771978964838308173945316041918426689538341386070222062138081061831666577879964925442049811307350269155685620799889880653785770807841510056211259304683337668573137788569570622442991483451507677715560986495812269154798213420897490005466279105239464673609106435467984593081064101417746342480300117181926025213006675843533727959241611184481138853598230066961409753894935749957736553571184164205636515487144871159689337825414072418026788537211517231666179069070706731262709882788435936543024180482117718146937763073346073932513735140340537085733357447572697750554381727030517362620437600362459189165094939224324279817886314638930294973317275660839676890897369670717339377794377734551874407363279859829995384664374062592110423487735661989189574945157393989276780622774687492177755905923732802992700408446018758652935514208960135085902113290841824266092858528019334881534531465062434060765764234437839787838282398344397806032729850911335812920613840687111658889202367665793880158366095916382806387351502371425182155504851749729648332278526572777935946977592169837404474445802486383475443582971676041753833042107809815219468313716628703996850610429387017534147253117896020285524428988373212665643392252315600974985359651332290634236186134348063167845337604347726845731980500210731252825591010380103203855248505260155107547014379492745620579020365878802723570361268625170451827025463696659313179655460686290743190888806104775446150453068851940654908432673917673953032262192467720849439325067873926335188977628227802017297444086213091634666799576213025489214724571617596291065338378209714779473350207427329433849964457538764243510248998922903182001726976188238072453314983020913128925377583743696175854591046043848483378191147451441845926015655903246874537678656183156874496892612989983962226564685940355525763720078114446358556980032726413449643049603218418986640480593978456140018947933094995282644862)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [31436512846421143688743,31436620998791220074027,33208012896797813872172,34831578539479455077933,372356974671531139325007406,499298908349729660140623407,461828407164722774384023089,1267801733813949064304158610996,30994017786378045936772819428775478,85080896432375420562882314982115382839,2545476756679745222442729477697,301058835699517911549023917,2476177510334555939558418126510,1267801731894731082500184086266,32321992601750800537358,295011108070930515604150054,295011107998866309462497074,286547594045691218167338803,232135009168210984311363384,301050276302181319259100987,20852545596760821504868410956486461,2416730996874286876269943756606,34831578506489271326527,25475964284228668315058909844969281,10385831787681637027841510403774274,18422615200298553850285640030299149463544993603,3723878398533872699523302987588,10304702164989264179208858186848069,232139436386788674066749254,1350403942564537838235371818387785034504007,276877220794718876200474441,297423793991242609478178634,304677644092602646525286221,276871612317917347922941775,2476164204180808097878546814800,3723878398533656460770491012945,10385831803403870842890248682510165,163512407106055497607063043837954627422,33832327020621847998572786104047459,8564166795415375396707828680810471246259459941,19960278077684648135623458087245670,3723877190198438969443599292264,3723878399419406447471489750895,5517636525144673884653660936211194272485404757814539196277,2228539928253491229706305443703,227305653713693358209013625,253901431413351854534924155,30830530399284500837738257286862717,30992789678531565876401078630061950,10304702164989264791711600574502786,37339579100173347755908,160191041225274688788032482229255935877,160190554298890186327285439160744155014,696978715322273208254870365990496103864201,3773396000990821726650061559690,2179031998089119331102979889035,33832327020622881016240913838118801,2337507670653596796545680414612,379621450331966111025305496,257528799168047884085925785,93911516579318920449091824344781834797997110892442,232141652212086035491198875,372367009952535209028392869,276872350151616285113718694,232141652212138812049332135,232140471224095774313158568,19148496369050663838468216095905705,19067366733056565541563028217403306,34535655966782994683819,291379459914890260707153836,232140471224161745010825133,291386101679608872731809710,284125905177403645358380975,291386101247263308504242096,291386101787695263788701617,232141652103999644434306994,247858130048466844135069619,232136929016888057851680692,232141356775963674126194613,284125904961230863244597174,232136929088963244075653047,276872349863381510915495864,232141651671449569433360313,479971885738901276459145149,2169098254481609845396737529790,70157743536567735218077127660710665136124384057279,146230658279074145205246684014941968321,152213238994951065304191844542431238083,2268138292737368874524654049220,146230658288971620890539735061271812037,2268138293327772738289067759559,232140322929415510847559625,160191121988451413348621129185427331018,19554471382127853062145411762231243,17282514677053410013820765561296844,479971885738956260898904013,160191121988442949982440111243145910222,156867484368849016611632218903063959503,706470171562447216413640861789610166972085984663345104,18986355939303433889258554485250001,15416493386689754300491601089566674,15416493386690197022331776322148307,232135009168210983774361556,27451890063097732700117,160187552244745882390460400270497421270,15577900838654786720336648629000151,473927257325489637652699096,489643292980479816923879385,478762960676014545556215770,489643293052546208128571355,470300479938712141333272540,475136183217170658032097245,2270491568369928514640777886967934911649759,15577940457572337426774320805451744,127615705291866770207005682755231717346,15577940472081513693895267054524387,1682483638330546918688232574334658287540197,127616029879760787607634872989960804326,3882412094814658515212719921127,42187464059653253292266685213514553041703345669393824557484668083239688168,127616192158830149749253019072460199914,127615705321573701272928588130626443244,16771837428415488374720427286204427748330215406,8564183137609780633004905094772063483963676656,939920938576030096657145988421692387989686211010435057,8337350470526535882881174801407663402646666193968625227763,137394892213579680765580949833655298956503653586933,302259054529776177244968950,173708786348176878813110803424614033041172548639548262943631391269324917086207]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2456629167786122786814313841634401825958923924591287170584601135622792335418506844106722763629425869740561234553449111544136723655374108215302502483829544364673022172335713692407985225148825586493699313100862090837888774633585835341304156810426961431849129745471322710367605566592088903420869978972623771603622395771867927190020419898426332327154456342198462815053327778312191936047302190286096307173316603305407870594902250937600161613119048193189568970712202991805377381661159618399973762405564394776710109651727274196269785984936741887217001243792817773127650390637029338661024778699115942391282320296289431393031014074604439950776052800620022968751992001377716248163988807554142675045423408500217797221013565387072270011944639139413625158033036878039822666960640067557838424277353600648074522166607756938313052611919233921581167899303925381669927153498361895301799210782189205052640225624219347659167788785360716868946750487040726274356501820069352166436269758159841679779717537891403721111064501770482047510537879566386282020283357051947405580003547701309506107760574619640298287718495314556794752579698915962713770008796370415951455814938204057925335611480870698140939157324627510745306800758069809650890093529527568372755178517741593541957751301433221606596375554717321080559055812809382481563459099830794338613777205010764411206999995200480169500965121449784164944675663909388200427908307541463247163041522074221400857561259093184362934455193530872928135253123829021352904911125201826769542356260982557979737570238830464489814910182158272225052424776355363433984989465479928205849459233040965570385228860764456443184946710970740802420981200959828170792124295255477844026911947406830074107817759094599612878894852396849345509963479236470292196556254802799198145186776548910009831622834438285406820233106700002671325090029854465148675793136376541729942656989701788022386639282458089312835675947986072599914451900927654812030932181567206203167993683243974273851232351928015078177379013684857201242400595105361758234026528255737009407263186586204606559842909943971545908076966795442761783857282967835010086256425860767569263722402662127003005476066685933316562234089514391357072096646614347646427589203345569531917654407069762571335740219739685854846394244216288454765780310854338434547569116442596650755953287696510821874971337388205721454031660240655096739299141995624349054921499045260173134850422088198941894719729572380809043584854298241231574060977898421385495826624701446611442897754629721835481093573314039464155280235346661933611428015213522298851281247754014124152611446327312281752196113771623735044184166309713359735849908641003844551393505216857589049483694307318310983927871216075804467578508972296162264445922990017026613616262269721747287692994775468333248708198895751693135561777458249699651635250377488595760029408289323931576670486865499248032226522919231803287422528868363733421734171228795494873789295132275955947805857848729096781257789235067250128150282221386655005832779165996446538226942713063333684102266723581139370153266270685660653540079273050117630810408304737031300319686178031108657725370205799528469533169516710428906246449971317805960718052235932619768467305392109722339259224705654661317728274739663317035652937277359515718870514388134775866205507865245125786335161856760283027922876867954196567312814176362984469208268197833924063963189309438149152165813292185875118106721074040702939409506317856767907122132403805221137115920852486168859426358054104209422697064102523102381681934424)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [160190554338505477690828843303833704626,769323143817802384361438094473297420679978015138289855,127614488287874265662590552745855293633,1257893368645937798705734523075,127614975194466234899862878536487803077,2387025271191850134064002111688,3050356800613450082207563684042,7258473613045596479436136833826240030511427617258768308430,2436561008569273250905637689552,33945864616762796939477,2387027691404438459362821806294,276876482852898336198138072,284125610047548080298367193,3763492480381408760679576803547,19960010633063415109118804873713884,422944492343497960495543400610525343712062212282844647930226579677,4248752881947676631532667869407,10304662544862787635142154567588070,139216595133461594868590993460864857041003139275006,70157788274191019820771417652012975373599321856256,3783299521305122719464814516482,2109681964609462905016877586691,232140471170105378160515333,2416750341606096287780224243975,280504588423245939216587017,33945864616762796939532,276872350151616307126081819,3723869935610197326985517898012,36454369591613561248030,51628402230519878820208002363112398718971798918434740879268139,24015472386006087626070777938876720,232513653047103410783572652528300035348623582873143176487628938571699423320387,6302382015758023908612012340445183974728177670876755696017,34536232493511633541525,160191040858812998741939433396422187422,232140471224124361615481248,10884075913310933051335554579268729427111319974,2278051485786518513479669782953,2317690958323325861345359829418,137389718092239824256752341533741352964351465265579,3109815400085126236027799706029,162184396074659886977672723665241774511,18580796878912343854659841780226480,1312278360575407273310472481599667226155443,31436620992189586905524,3464723423825377850570654412456819625810457377381586275920057136880054,10750244246118282175332815999264336001076566463,162185370066125327062785836501350488515,295005499576070600296896965,18580588900150483408231524714158534,1045430516531611470137142120123205565815240,304677643984516255468394953,88066000864200967174638622512568631867370104068568,291386101679666081696848346,302259497341767511475591643,282921849910760229281208797,303472555520296030908193246,19148892559436278196900187464538593,20041288866599567319883642073782754,278086146560290307428063715,70157788274191020063704761289083801702456093350384,137394892213579681252556919636943135877037246159345,9318494850471194658385760807124979256430819651774373763578,85080896432375420562972393574148479483,152212184289844637297502894512967916030,22067984663789122097595784727140863]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3026535045438290309390779080415955992728458266087825881893254038619499194673605779338830116846263116747694935049270224999290014384299850889235392288586521644260553831137537567181958107316195777858969438898288824187126014405465584563630169822817493657086466837081560164467336300603900810945729692777389866454700501127586389330907740584512915961985593030137593610648266016314296426008077014885037281351810289778150634983800640134678308381002822884795357912205614322789031566335503891914945181667860251450216902890608280372858862909246446422731921165466936688610851369527281970341935317288132473594003818032187338398560291133221277515477935549706814896051430706059169254771628068638927147202023418403111778317463446700910998198484035968337112125953878868821569003274770859474403255915616579812878881968691241709745876158079707568286323885235725168891254783063412913203747449942227308255737190054664518509919694192459614536999861695576034502396323489223439380821115765262115827278968462544955522794363726636549035531849260690627564586503403563411699025038231892329628121027184164723477181917808388192527200286464413537035980761012544811976846805572509067761370416317566522591862293030946100206161515193568521344196440478846575682223453439796827655869464860949656911480446510504406898937834834168653258506836792419531912477920599754403085038409420800367823341708273497202058652264703299497095904695902184885008177527101440295277389926494420313992997951590945204646375600785989713159056213435128696464443317627208076510438547739837750662770747257258926278909764409408728412099269440693449523716578427494050878039927497969666357863867584735537621274046117188266784697123575357158391988939269736904877145430264356972137277225375715945760615230375017145395245704031877471365669633890135427660998902086566334408380466162283320728884322623298561388287383846868631120658309796918989165885712419114592674468431212703525379086761016581458849184560807386788469756604448248333617948512241151436356584993375202986145885179072220514618550515397063917895881240003122091241735477949147996000679550308502222757076631177603932763271161611895080264407888150404269881976451566405694562639670796528823374563265451496703330046531202343186519070925289311803149751983293465601172305131717695043019278308880540115123784797389719456695648460772574820813976434796901329675786070906552261133271988969773045010253425685885306493453181185337224065507021193218355188410425593615511423161323553956019014402497688595654654671038733660664159401117792151208248376556786913510307075910678980371847807058274879769837702710634110557555095759444805295655229961674751606517251873019690118223382876616422878473346814161967699327520091107501343266128650342660741169444655088085481334018163452387000121352448791289330169064982081251544442019595384692238168122242701847871145990952525961187012825568114683495892219507074760181748045026929143406118268801414440742116167844891604279940605712854215413817695986446597743398561683559417541221534082322638699485094346166144093476235223739352131712005581114288153774105609522587360883143556693134526986794851029768128455773629)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2693845784153945568554172946944,574732601542172836365763706363120537214392460075375121,152214456147506049216739146477110041153,19797533467904150984931189452053058,310731275904626793197345349,257532193476997654453525065,422939871587364294732974463432946249474969299856491412049550940772,3763492480381408793662777596525,2198811231504868485607339891314,18986445070986262760897520392870518,18580588898941410014648887735097984,2416744297419774144186209966721,19797969284462789176591503024593538,302259497323739918826576515,264782796915690818899974788,19797533475160214785946788879669895,422939871072433819649738087458107864478802297722045115933373274761,2134500915769491979528246473447562137082507,257529536695491077269887629,19311191453972050033440985976937103,232139880567951265929501328,286549217142820971910404753,281713809678976314161240722,310731571052531972550171283,288967954225904319668951700,272039155990699149617011350,310730685608816434491693719,272039155828466208938662552,20528096412485771998985362654370457,170825595358314251832476382332236864154,2347411190672353503639511243419,2327604146206774641489642265245,2268161263655908932230970350238,18256070309009600186567950853348000,156864482185931141376905152511509666465,2287990064949570415098832362146,310731275904626793197345445,162184396411409803908037656135575018151,1225144141976028739174361848069229215357609,310731275904626793197345450,162184964348595311136460916043357887147,286549217611371267902937773,1328618560327601152495490744129404183911087,18580796889794299598726393346661040,281713514260855157166185139,18824344281914887105900260024654531,156199868257376623824450305296642218692,3525793483219752968948071668421,18580796878912639056608216661498566,939920938442209291912350044526231836372641509143616201,2069066346960383416241683687847429981346508,3109858921414632362676747082445,149555999947957450739968113217780456142,1339513580597145970206311195424099762445007,3909573130188397264,15578742755162507074169944195603155,18662085013551253730998051965770454,310727143239333995910011607,324003336069832340022926040,1197921552622175403567338117260794976934617,18662085013552139553101732441496283,430395450176852902573906658,2109704938627686523795890641635,3464723423825255217997195133757609344176113831345988323101059625294594,924955161943653251534740723546519789841053998885346062,18580588900150040632295350819232528,27585225991437224429773004887726865,18580846423115005920092534415039250,93911516579321580122117104497046644902451081419697,10973213573848230895724080770894039241407339448,93911516579318920449091824344781834797999526812640,93912497991782728273780303066994693671981661068258,3464746469728345024694135725420121698373327079554526979063882810956791,5738357796704647921155683477027837963950444354762047790079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 674152707129426382963891651147496761462076318606841302022400589488538006228376878261715732107159306897681872855107458504631519174253593318308198186703359761943387572368145355928719425000737606772928259428003714163001517497429743064367474293091490307157099462642488740677815453257790845562648202680920758917605291626427191970667240906469248875402334592405928689836036241332475498164561862364387748087903407852482170351811653054079291033873995415539165965324356083897956115222334789738081914429131439795090037532834447949320874744679605119838959503516479377642052005726490614193663000917042857384158277140580395443898360911116469748280680839682433002052073195709252496660385367897614878332876976136157894867961815373029454599652501146899423134422952039512950885415949469740024054145881880214132098185926371983402796213014388648029428976430404253596652545186621459695378875713660573136478591492156433158561448724181511032376814294328885463620625202465936252135222574526960353444815412604135687671275801863137313156177626127134003979954719394745691991614968219526568550460848289542706244346986986663939669085173547567714024197527447581697680301545644081161654575383809501342790425419453503157679782295962870910768836390732165514473740404536074985838042224933072322769324658919530243231535709891283368966149378526836755526689583486846772897346502073489528491334730317210645679589317455127570760366722353020139340800665131514001963014910982212369556782472868268015385344350246649077168211861349607378028011855808998579700318125765737704564890035624024581940949969686169306936082681089593982134593827492644927274923775746802746842241844839698597046713139354247559360642099581031253838545425044864943022978508784871542459574533915736174837816697322955567073156771003257397451109092460841761330693124054240796167198732749253940601897131961607283034789079220936300423973812417501095937179625079712101277035535974194131742562536761483696838803719535421346543703577958925627301382799241703378501623919869723008667366831075477880920148752016688066285419261898017558842337289773953876540737483256581562715389251532640066072190374463035009888291562689906687701105315827003418665604325432387881754058647489187552069980410531052997980548847588679073569817127816728442706133704261834065788039841998108796241192044256332026536280451367306762224047825882446246036549081166137844764787047354429351099289257024946899443702551323284824528328999851107940573824211832800360079948622568937175637697824064984500945067513392502852580542399795987309556728237511679635195819803827198628114394209088482342172543381009174845694386297768179319345511704882202634218772404101316171442904721815452967363061924030953995382404943037636876123324408519536671390933547149153180582884330679624201694475104900567702535264206898941804857880537283078138628658032007572970918190160643281244741949944327243725467679322329669795709943089636940207951455974089614594666731960801113303301282529446592180527566715632763167535245401158914049739364804934483739440045963432961309920086873734116800787917107052416146458571727360856504768597512383559871282780274054148219983199594121249352270338862432939526615855199937340182623308465784938445080222761435534968928066247331617)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [310727143239320801770478983,18256308061203925556432177976450452,31436620939409270349205,93911516579318920935958786515251030904436157619606,93911516579318920449072011258343579019734634503575,51628917247807064124530034954175966033021499900617252201078168,769323143817802384360383300226719824359053587744333209,272038565460624654140480923,18580925650067413773194781372980636,18580588900150483408262311039737245,260559193819518063907256649586739813790,1045432511915256424927356452833285079080351,33832327020622881808973414771334560,70157743661808928074830139078053885679784177212833,16771837428415407284699715253805425835171945890,259946060457370807347813795,769323143817780596318797916207798860396265812092296612,769323143817780596318797916207798860954773743100796325,769323143817780596318797916207798860396265815313522086,769323143817780596318797916189662464344803967702506920,769323143817780596318797916189662464344803966091763114,769323143817780596318797916207798860954764947007774124,769323143817780596318797916189662464344803967702375853,769323143817780596318797916189661283753183248143588782,628634369298931227982018424846910246751123297207964212124678659503,769323143817796939842512565211301754034188070377790896,460792904452168211682211568226059196782367022689749673403667226033,82964478830064528233498836609641945058027384316270572070346162,76737593908560940915773733501820088569586975701443922508422579,28383014287976490574160595421929472480978648409722348452033857460598513076,63078620532359523573667055716920206437260833661490471568514485,42076510453459102103399312824749082716341502114065425493702976788634049974,3464723423825255197041088308335555540680179992739121465373788409208247,628634369298931227982018424846910246751128132910828339476464704952,279557723438746604505288491592957582046292292935614498303582731237708430351801,1047157852366423508027214489202471308706675868367993528022364210133752888600300977182135066042,284125314881619706343038395,17282514684307407527166564025900478,152214456147506049216739146474962558399,2268163684311957701234832448961,2268163684311957738618227793347,23192685127697426537426477688280710331798968434208994664928027710901759569755224939975,28383014287977294411053496300658819340091127300154570483469889100718579188,1524629843655677662971329819089382876421622,5068892913295392694254363831936670434072289905927459389982335654731260,46051039981441547245428650535400626746995906586748459658256529483931131391]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 818966560023759230349989925609674541550852080181639078157403593615645208844315103486709013610338685996547245295864024533311347759278469475160663880404746247804277613886205171426907527030728850382479117624261313742602709269221597706232129186779098765969375870014522265718827520526861841207066070720323069530039933497663054274531852609907696002164093906584184426131823120445728029474374486119460680242150110722406362516784412412232923721233627351931590451187044396466642733566120221004847267093706463512851146862995812040103652577389733100542758479341038219735007629106886508727147029706413092679859572749635914709208371144997419732158730438735078644476734260217656243462378379343832403334458499352465671906877796661820702713293272599791648858307551161817447376523209936636920895557217814945738905034856115790588085568058718398859771556814169669477710779305514804822457066451951809160351926140102546152204013489955553617538470583317824958979059628146072968303024853048142850061890411015221611064816067851396967047073211040495008408859854465837188500731369097275897460410514858475288142239960691287469923676593272566878010689038725171670453077799926761127033752690979062403415411877791934978316595625441620259062165402747803495182446465236590517594636259376299181557995342803521698675082068137091903339062282915054628314016360551431674798406791469328445802342396915155489340205552537814075862910440872845130041630264467982244424086752784517220034575940590108625272820857924584741416807470771788380131465643487460352865284500064176863039457458610008859766807207269010330684325518855975490038907629920354908607581051048325871199501180188665771377404447986563176259333691918938153190430893300269309719942853804633883683399389714466274537386167427675070858232780254385992763674346518528022231963550808000557029842461675145762434144125839839246739466979241809547631854730799976213267218076265352704446516705039585754093159851208128534320975045703240883026391709125217037865466209428536003873426456153946590697677518333181586609996740865804477812660964266453371859219930047878720340987727270780856834947965394502128652588687555944285903780773231476540592838300189191709083858494282280357531425926835971180957085638341730030281573649162216678157602864968234610849383997037569099058447302930928277947455445420081716026058288276961833542115145147024351823153200451470356626752791839654095445290383442448993050118102791884305336574292308608445520439646874192097545673189829448306604107505392097797844555476567615879439381082490201912291447088665410353810935768195527824648135216381694695718934462229642194489845250444573119875827423638617295989124511948918909525777717543254225951541847018128630637222680920316265299570100817122060972335502473667924770315818674190417491118910249198203133750069747786140238767244659319103639210477009121803583609266101237496251808948114883253084951127411903584243011021272021545839541606060638887221547293798163267454300992308989)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6302295194155258645043592529574303987485432290132536630982,2085377960683808421011162302776104528420554,18662085013551253731009049497968356,3525783811222792130969212165861,11463808176186391656380860748732952616545591147,310727143239329597863501676,1047148401221487712634444277613066903450511156446959108402094565168187075807185204335963054079]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 123635268354773858585456192775120901671760339788889399640296929396371370589977328678122426978853454542723018973609070866768944025519602381652373799164282750044237328769625045475822578600007911429148127440570235962325213932686697495774894804182477793612998478031605967858952077681264593634394065580828748573624966963207747585198691256655861795662550698862159853606904635616887686123545434587722779018597574532792920620048420537310068427212788159119345167689150049259520302354651096618953227180432036059113749408003432758999808766904588371473997635139633841865278309335877358358249623544471611941912396791628499709652344035449112217145855097055171748602516645684508158611720787741812547666911610013316981686835839214538800329062978300784711554277059477907315873669799315496328209401526761493889494209283947292666789494410267335558906085019645235856480630394985973136768461744175848988274529133347889157945649213064223056224760503893469058128387057538797735538550475389969281503951106782557293896058367927403562473795611012813817852022530284096926151635702405553933388313162002330528553010871744699180004920915332949959821118679363477853777848380177565599175720060522485521486707177576537647891248350978094698203553681240201008993995297603118037182458393003089467316981418164534043885485973999789218191868687126864172908292741915285023994975827933637749262033361086030599391396190421540858733103145617186987107008828723668582744578127693879408269240390350597337222122061233265204239505778731022571084257606152100855089055449010535347133489292732827024723059899792933677157066944086000034030995743541887734064541559785461417292440085356744256144582210041592202780808953207984310473518218886486291691295993884156370399292450329281258851919911697857212351726550177960191925594770807613138804646129111345980447084206297436915596757463128480052001356622085667443807729192010049653276787526450553123563440391563923013806274944833457171797944672864008567534930319453399753690752406307671597837812209129933969828131461996103129099321196390813752462331348848617265886433591734725283181428577643737268542483049979059656663979118078702838098246367391625973098574562862738869686616515632714734001835182941421657378668841991034789798515256582520700714698803395963531599745279101682907888813441920915385913892063187168469524316529894479437728499225855565808013193014717692966093419371786106092580304767120957076665765991567554572407794091324848468727049986147431126800561586649323133819509138867754759513658436382989235712052287822747719732770334827441240166720445738710333349027735198542596930402344496186903829981184638948839799432031510496161819947487925793425134587710975847965989253862767930567928451990632487590577639398436202971558015401291476317272273956846461717)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1399390646507127887741804290616815504367775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 160 s8 8192 (Replay.Compact.unpack 160 8192 689335280184464999117185988865612747855531380249617438954903695994141905654177575392623090709795087582167404872810309906516769149429163622079841599177240441726711778754568563498070286323851030775447115320985573524377518225610157613500519256529122144111701185776469211316283902766988320272199169011689428624278489986368652603741096049010770047131371396177158652280125382031972374105268417048496522827827048319930214981837744630411048340281589006255201793964409793353939530434814552415710267980925900147245266519092025317665075200845903455472251791358860250515686692029085843991586834071872375620607090031306777539660596538118349068501758102153528177356183490019517319671567801986725068003946908814189523753535899429690967340149823540955992508866451674312258203079163548059186661690149220024249821150794352124303570452221514075377073170190137657294252)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611680756269607430225834720155271749480002165298692096 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))) 8351
  rw [show get s9 8351 = 231584178528552284187732611680756269607430225834720155271749480002165298692096 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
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
  have bit8 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284187732611680756269607430225834720155271749480002165298692096 : Nat).testBit i → i=41 ∨ i=64 ∨ i=112 ∨ i=152 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611680756269607430225834720155271749480002165298692096 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611680756269607430225834720155271749480002165298692096 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611680756269607430225834720155271749480002165298692096 : Nat).testBit i.val → i.val=41 ∨ i.val=64 ∨ i.val=112 ∨ i.val=152 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
