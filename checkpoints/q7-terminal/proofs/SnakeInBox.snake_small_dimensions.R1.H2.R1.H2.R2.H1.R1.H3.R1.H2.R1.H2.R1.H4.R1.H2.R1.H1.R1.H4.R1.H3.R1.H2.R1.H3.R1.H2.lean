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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 20342374440963) (leaf 90718904295555)))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 40134926016521) (leaf 84122371432581)))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (.fork (leaf 41233498071043) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 42334217674757)))) (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 95118293049477) (leaf 112710479093893)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 7527046280383705464964)) (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 29138736029715) (leaf 46732801122323)) (.fork (leaf 29138736029701) (.fork (leaf 46732801122309) (leaf 86321931657363)))))) (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (.fork (leaf 117108525670547) (leaf 117110136283283)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 47830836371475)))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 101715631349909)))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673615379) (.fork (leaf 50029859659795) (leaf 85232590831888008332066826)))) (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120407060603027)))))) (.fork (.fork (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 1286173)))) (.fork (.fork (leaf 103914654638235) (leaf 86322065875085)) (.fork (leaf 121508719730843) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))))) (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843072142) (.fork (leaf 88521357631641) (leaf 123705863954589)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193)))) (.fork (.fork (leaf 123705863905425) (leaf 23641983311875)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563))))) (.fork (.fork (.fork (leaf 98417499201667) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 29140078338083)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 99517413499043) (.fork (leaf 125905692565667) (leaf 125906229436579)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 1368103) (.fork (leaf 100617059360931) (leaf 127005875298467)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 32438747504683)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523))))) (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913991695816810634) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)) (.fork (leaf 130304812884139) (.fork (leaf 97318390243469) (leaf 130304812884133)))) (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 91277957943850287122137102)) (.fork (leaf 97318524477583) (.fork (leaf 96218744414351) (leaf 26941189365801)))) (.fork (.fork (leaf 26941189365777) (leaf 26941189333009)) (.fork (leaf 26941055115281) (.fork (leaf 132503030849709) (leaf 132503030833297)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667))))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)))))) (.fork (.fork (.fork (.fork (leaf 101716973625493) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 105015642742935) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 136901614297241)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 33539064504365)))) (.fork (.fork (leaf 68723570860085) (leaf 68723570860077)) (.fork (leaf 68723570810925) (.fork (leaf 103916399665325) (leaf 103916399665309)))))) (.fork (.fork (.fork (.fork (leaf 103916399599773) (leaf 139100906021021)) (.fork (leaf 103915996946589) (.fork (leaf 1564735) (leaf 69823216705583)))) (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 105015911243935))))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833759) (.fork (leaf 9371810785588751483038) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))))) (.fork (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 57730333745223) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 128107668906183) (leaf 119310502125705)))))) (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59929625469003) (.fork (leaf 121509793849541) (leaf 112713566560397)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 132506252353741)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 51133264076883))))) (.fork (.fork (.fork (leaf 48933972369477) (leaf 51132995625029)) (.fork (leaf 51132995624981) (.fork (leaf 51133264076869) (leaf 51132995510293)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 121510330785989)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))))) (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 123709622395033) (leaf 136904298930329)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))) (.fork (.fork (leaf 121510733373595) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725718605909) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 123709890977949)))) (.fork (.fork (leaf 123709890928797) (leaf 123709890863261)) (.fork (leaf 121510330736797) (.fork (leaf 69825498701855) (leaf 69825364451359)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195679) (.fork (leaf 123710025162911) (leaf 140202699612319)))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 123710025179345) (.fork (leaf 8302034753247350751392) (leaf 63228831637603))))) (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606435250403) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 130307497435301)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 135805324288199) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66527500754985)))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68726792429645))))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900350637) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 132507057627309)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 141303419363565))))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 7852679267) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896947)))))) (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 916112505662633731795905560626)))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 68727597867123) (leaf 66528306159717)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (.fork (leaf 136905641320629) (leaf 139104664576229))))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260759) (.fork (leaf 136905775538359) (leaf 140204310421735)))))) (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 69827377979507)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696187)))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 9408965512754617893054) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 141304358969585)) (.fork (leaf 141304358904033) (.fork (leaf 141304224751841) (leaf 141304224686305)))) (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907)))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3547567)))) (.fork (.fork (leaf 3358995) (leaf 3326235)) (.fork (leaf 3408169) (.fork (leaf 3457321) (leaf 3326251))))) (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (.fork (leaf 3457327) (leaf 3375413)))) (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3359035))) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3522875)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511)))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3178845) (.fork (leaf 3211615) (leaf 3244383)))) (.fork (.fork (leaf 3318163) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3539301) (leaf 3457387)))))) (.fork (.fork (.fork (.fork (leaf 3195245) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3309935) (leaf 3482023)))) (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3473791)))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138823) (.fork (leaf 12885426183) (leaf 12886007872))))) (.fork (.fork (.fork (leaf 10604339230) (leaf 12483387450)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 15301959780)))) (.fork (.fork (leaf 16644137080) (leaf 17046790270)) (.fork (leaf 105562780467216) (.fork (leaf 105563719991326) (leaf 105564659515436)))))) (.fork (.fork (.fork (.fork (leaf 105564793733166) (leaf 105565196386356)) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (leaf 139650057355316) (leaf 105565599039546)) (.fork (leaf 131953878499386) (.fork (leaf 138550948364346) (leaf 139650460008506))))) (.fork (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 125357211287616) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 8, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [30, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.upC 41 0 [40, 43, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 9] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 48, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 53 1 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,362875617185803,362876690927628,362878838411277,433247582588942,433251877556239,59379265671184,464033908625426,464035519238163,94567933251604,367281180872725,376077273894934,376077810765847,393669996810264,62015180827,62015639580,195732667797535,477242008440865,512430675628067,477242006474788,512426378563621,398961164933269543421546535,58794086440,55033827369,63089512490,63086891051,204529834561582,239718501879855,486039175204912,450852653797425,521227842523186,486039173369907,25503961142,29798928440,208931102887993,204533591281722,208931637792827,486042931925052,244119770468413,543221297156158,512434432610367,508035312357440,239722260697153,244120305373251,552017925083204,31410196550,31947067465,31945494602,33020809291,33019236428,26576785486,3664450022650534889795930886223,66311589968,67385331793,65774129234,65773604947,65772556372,67385397333,66311000150,66310475863,66309427288,67384741977,67384217690,67383169115,60941766748,302267762492004626020765789,274910391472222,266113224183903,266113223659616,266113222611041,274909317206114,274909316681827,274909315633252,257312835670117,257308539654247,547622563254376,538822176313450,538822175264875,538817880297580,279308438048877,266113761120366,266113760596079,279307900129392,547623100190833,543220758712437,543216463745142,279309511921783,274910926442616,279308974526585,279308972953722,556420267085947,560818315169916,560818314645629,560818313597054,552017925607551,552013630640256,379611858025047785011482754,295012731564574974149791876,2416686261896018120986900336773,295005647204103767823323275,311907879299243541086212237,23909610725211147210894,36780085392,38390698130,40538181780,44833149078,37853958298,38390829212,41612054686,45907021984,129756600832161,116561923903650,116561923379363,129756063436964,129756062912677,402469848453286,411265941475495,398071264546984,398071264022697,411266478346410,402469311058091,402469310533804,411265404080301,31289353326164871090351,472847183614130,481643276636339,468448598134964,472846644646070,481642737668279,226526510551224,235322603573433,222127925072058,508035851194555,516831944216764,503637265715389,2476167837747515523381427867843,110874169540,2079954478262363281442927644878,111947714770,111947911380,110876397781,3733767402735228284338795843798,114094936279,473913975381508598435877081,2476177510334555939557612818650,2416750342639204063090515775707,113021456606,228513546299462681098326242,2228553225847193157073919119590,291386101679666085457367274,102286266606,113023684847,297423793991242605182685426,28042366043830084112628,229723062631056051436032245,232141651959884456358908150,478750269027835068952154359,232141651671449567822745849,272040926715923665818489082,232141651671449569433620732,113022505214,27747218134252147839232,2991065041759606170366186557697,3783299521305122794240196153602,2466236504464184582819367489798,470287788290532664729211144,3367337156862788469287586763018,67797605706495997883648211980384342286,102283776272,302266581756288517379789073,461828407236833154376339730,3050424501049752422387882791194,111950074139,102284038430,3773381483992414502928971338015,3525797111177821447951515521315,114095001892,284125610047548079492993318,3723878399419406515654096589095,1881880445346907620353327534378,2079960525695456527984223686955,302259054529800367040696622,2466237713242430244858865783089,2436495720376259463441191571762,2466273982050450724810612576563,36749283289814641971510,302259202175839138057359672,37634654943360616010043,114094805308,3763492480381408740881655828797,302266581756288516842918206,2476152119350389026202514788673,85080896432399607344424866670119424323,70456386216624323759461067773664432455,372358007887384040822149449,116242420042,479948568225676996370370892,24989077512599129068293976579412301,479958604479581744309408079,70457359891139638563532955323616923987,308312981777792938081489238,2436488466673677722497690833246,1257898213499594034883698889057,3723878398533908723922275438948,116242878821,3763492480676610742045980365159,2436495720376259463445486866792,84567298409,2436488466673677724694029635946,2060125676673734074760981287275,67798417171261757632956485501488140655,257527470516024240295743856,295005647186089369313841522,302259497341767517918794099,2476107384224474260752938897780,302259202175810550217937270,1822468994867658184605565194615,3723878399419406482655862362488,372366714822651027402133882,163514598081719703039442622885966909821,305893801864919384413311359,34831632655246777520513,3050424501049698372594478256516,111949287813,2466271563903663596975080739206,1246944813012393125806699218289617168830861,2347400303698572666690706477455,489630011036498777707057558,3723878399124258614864468775321,9317956058027188911068416241286539404453251273538647953825,32470161148251430588835,2228553225847625515833628430757,454574999821002989960434088,3763492480381354750475570647465,277154422952952319776017004200585204142,84416120135592052156078966266611765679,2436495720376259463439580762544,297423793991242611088888241,28337117550869238256051,3773371812585659403318149386676,4540129834176254390,696982703574187872805471228387572096930234,23909772878986988360123,32321614270791040504253,3783299521305050712447506158014,3763492480676610709047746138559,470287197922664710911758785,276872350151616307126079941,680637185043761743939122031412482794525126,30506011840789780536690616122511815,3773396000105323967916474634696,2416724952245188739340851319242,232141208409159846461411787,2466254643221995685269370573260,282920816586847321784848845,2515763782460643948986347033038,763345969816072636750460579405562890805908394743960015,278084522940520851268702672,2387030109256474025168583266769,2278072040624667082946726859218,3763492480381408751883483222484,33945143970446965805525,34535439789602838221270,34535655966783267246551,29517817253581004345816,30108185121534821667289,302259202175839138057458138,340930363327552033328271835,442483380261475680100225500,423138205676134613663027677,272040779628476411782599134,308303831273901288814711263,253902021312832249476518368,372364058473490014717514209,379621450313938522672108002,253902021276796855387787747,297422908529495076428681700,19554540751508868847492566442054128,297423793973223807016079858,1257898213499503969488221245939,1267801729533547841065361478132,3109856503562975099229216084469,30911660032861337989466484223644150,493257378863210619048628727,4090253029095270880087980478969,4090301392622498481251604566523,4090301396164705704361229619709,4209143638755366494641562391039]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 149598770106559426579258289766586975972109794320985674571195491410654326693251347170600953564713563725924932167284786892853574801062155373803205986629366902834461982097231614569922683494763217545229411668404168325709424841732430712087260610340393832048753993486750645998188188875866918416909243534737000373071696449227541873993505998647283659354743157489900829336990099930489337178314599798078926991716842108671901497213238035552509507474858620101929971734860009760842794984023545532234523777826919349984738824558590462719836740270777282182375009667369789010262292054012917275393782125704066435983227672369557114794864397175427833265093173287497753974723756963522664362136235409439594899831755677726546742343111107590036581592147403022176756253475842994625602924023311751272226720963025749737801562524983390088726823824413027447410226144445376210566760084485233980263899429510766601614165796019217170644441258889136898685254036041511778394964068136834966046098099671260796469852373394736631638188950622853511986947333690311812481087501477573225570803267022792474347264889161058066358624361051512240160355636191627949062342221379161066857888660773177389971705769399126816696609033791972259114694335719447224706845495679334864426286872872023487360924278952707475866875369522028280580887734851466647154608191325057823812267979760268222508972051400183947247887901714268954570682041712320186328000968678458350651805329775047085403642886073961790443604130446903055054667111478188868532327664116517233279793754326990995025301021130962917863443711263899795540176545696199692426826895018936780383200210278477792175219127601651524309866725879619311352475146344794870662815335392792485628359887204877065524685790479752142039429940204825983244993570420305175762242277130199603682929941539532578905409574866402717528178114483876963813463801683520391745678518297840299014599787288879191068489721582642153896964492556912511544623658689813250654430369212790524715355466778245347896339151002722287833085181308075774455258519606511054174064185501687319520893935627429564499746871388959268492421120969669025666432262363088269264651122426056672956149718110461994633729139971529708601177242299635477323759679194349648915313007631121560022989251021910352339864098185142493424364546368801751682528782380776545666874328063031195747130497927879734767217310883763852180592811659483477617219166889637131253026831714261082782757981901325352178376960437642715657924595304977600601604225193444709107189238924821530441513849096467944941487303617540098701946638989243325382757026229690580017829838986469739203790281317909196100222806400819075421482112121479868900455775496921299299738563035236886162879760747782292963586846674297791555750059220491896689183689746712386099882343982290050390168485306563874532802675378441064186098169013950559979669460986916512312781479144755318840389176877701728611335262216704359230523586557131065287542460057097286526732322691575769697010167834616758487184019929378194196412081810050408760656563069892142141908723326442021957513455533737982069970304166565240481204955094368305539233210712320986441831129772765442521662401124266354205101074554455117332596904665488466790207923287391507582980649998013750553675548785748107493769571294401363231977455033489462833419930065273461171407015583428617269695180671117004238559005344495534843572884034169868045494146643651020002651215081895250710094430261920585977388769001653415906666040585661609190235843201039473741519588798843113093840760796324193384785812971684505688520612975701892001441738234360688468016057878825201739532711701015804667634848187997074285278713482736487467119642964724923239463906091476925485817470830201614409011054374033193847019880027281241618865774814185659381987735837523404273634082921695040186216391053341590462264294580222640669457119151029114655962015526952646117374224392483392918999527270828329501260867747905005260615055697305696787818616185628197021075611065089338867847486937949817615119119392966787981209536300435551808668595595730805716318892665081431483449691276637835067308814148761395238897733527988084067334329525991317551717272147151296832291577121333830137066631628694248950107947701089584847917291884757858630416722987288161121440803967774254969981795042306)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4129915477421837873158001594881,113023029762,105507099139,475112864947218479671546373,475123491568991181428036103,282920816586847326348251657,282920816586847324200768010,282920816586847320442671627,282920816586847328495735308,282920816586847323127026190,282920816586847330643218959,282920816586847320979542544,2317687329479453304041910506001,2317699420803901034147696611858,2317687329479453365614562578964,2456355958758781312716815471125,30255578934535570723351,34682797512225863111192,28337333750042583896603,28337333719256258318878,32470161148247404024352,1257898213499720155471990952486,295012731564541987458781735,278084522940520860127072809,2416739461273719756116578144815,162184964378319168934655794120283394613,2387034944959824541287104647735,30831778316589461103425851427263035,2387034944959824541282809680449,19797810808792143628950065310077506,232141208373131048906035779,1881891329073773311748234580549,264782796933714012697236047,75729799970727545523862041316817633639645209935001110085571180,102285611632,3842681951956134581177951195767,279289906678997778231399039,36306615475246240862851,286549955535177423356170885,3109858921414632362678089486982,317309547632615659758158690172641915485339541842367116,2287986436843855914930518725261,380168002392596665094567311982422365111180523290694293,295011108088942715088802457,2228552016921805903403476980379,37045314008291889779357,28337495925805704811167,291386101481450518387626657,291386101679666081696846499,295012731672674566862410404,2416724951802412882353000190630,2436495720228595412470688682664,302259054529806964110561961,1361255759516408360197053730528824851632814,15578742729772703643040896451089074,36455018197933184127674,696978714185903634628921937929201616294587,298634195694498312483771069,297428959638095568348844739,302259054529800367040795338,19554590224376052361844830953804499,308303683537808117436682965,2228552017806835285577062617834,28042438110221288936172,27156489916752268071662,33208084954392925541108,1274166735480272073760805750426476581229303,259947093583189105867264764,276876482852898333780480765,3050356800613450082206221505288,3050424501049698372593137062666,3050424501049698372587767829259,3423140386208715533,37193104124854432076561,257529537037775644066321171,2278081712621519810338830160667,222466703393909317098967841,27599482034482358162211,303470489268775985860317989,1045472393785732161168188804388404248711975,631635859755516942799583184777927449514799,3050435381382074904257051628336,36749337333015270101809,1901671769201714720458137408310,44214974365898902536844484252674918008472383722296,297423794045288006176936761,2476164203737996141722784830267,275661652363574724636480318,74445774203715786664649797383481398087,284125314881608709078586184,33797732162838648165197,696982703574227492932243028544802441139022,3723878398533872664338930373456,20609315192253433193377055350199122,459410703171492704633394004,2268154009510857614275298366296,2387025270896468041701338911586,90989450219101622767268362187481719517346709640037,1260165177169609706096111527340017896493736958324052839,2317695794468947829082900403049,34481304688683962324103680413307754,33797822254624552358766,276871759909884328860095343,295005647150023189973275505,37634727000954654069622,247857539806734889492550520,2386996253282290156061313078138,3882326258719940343936451810172,307104350277216629134726016,307104351286161486278300545,35126834603619243168642,2387032527107716926675613651845,35569556421802632582022,27156868263103848158087,19960278086147424687383575307228040,459410703171512495842431881,276876482798848542256010122,20041358196074371364461795717682059,459410703171527889005482894,302264662988605082016060303,264782796915679820830970768,454574999820965605759783825,1267801730861713414372449489810,2416735833905839001066553906067,3050430545678850488933465330580,149555918818317829568758157036308403093,1881896165367509749794790806422,162181394238419629127263435800323298199,10304702164989264179202262459257752,20284578701906152033814639065142169,10385831803403870788840456084296602,9087618921352024811390322480583579,310730685608816434491691932,85080896432395979681468187071650698141,277154422972770233947747054236986676126,1248192555934793988723529972610682611881254232887858079,2476109802076023411418449384352,10884048715314325628384766451984207245547148196,696982703574088819461061451322748981089213,2268180609716298340578940163006,16552347919230330174861205494043583,253902993706008952314042989545632240577,149553728228934443183880227142439539650,430393531643407235837727684,156867889997223168684656622728185385926,296213834703536110908838856,155537363669712743397447774189347935178,253901135869125508853240781,11374665109683054191172298726102713861836641230,285340734711847580704871375,232140323776226382017631185,2436525943521749829174854390738,276871169560024181851689939,17201464286141474253042658635289557,2387033729982698209564119110614,163513705120849009428325977458597368791,155536227854774942888634960038787552217,232139437827973541247882204,1901701993380420958878332621789,253902021745186611139285982,2179039251643496560531780015071,308312981777786339131888608,291385954105731089848112099,1225144141976028757308692116446991446184938,494463942418609938515956715,3050356800613450073411470660589,3050424501049698372592063321071,301050276284162521898816496,2476107384224474260752938996721,11106816582590939504150934732870630285139514357,2079960525695456534581293454327,3723878398533368230394339824632,257528946850100063522165754,2228539928253725423486414689276,291384329783294536016401407]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3526456371678432423207243630780059245366011653794181517955059564148203705795860987714361124366851562650280077948055173993597698861284200135721091906878076781409784859315235181424097914010421825154145353521626542115790108131642686919997062618063249702096008357844059016992886998889744929845140736416166532808550265555436221826661713085864524526104062328975335072816997443323655111264759595098800066078441264261958123758961409946201576983206923088885664511365602669780104008038823512884074089070998744078484181874451449733072408133228422107587944476792599428797849701671222256750384379793235824334647015867626010958562323588043904838933111054964128378360369605718317472220479162847083688321286054115998621245645661632969184003228001343011679657672067660265294147879853637040284069471056909162418970701336725450643956475508744124030620891875591096826704724336832874085970323575661232006604584197573027948762396316709978467309968528304831364450716932946387132070404142738794207216148349376612535516433446617393125614257228217269720783096727630428359261052986873317852355091986004707745458291423862324287443390364717223535287826303101291366475002338779143187339262189926536633829813810541823482055278762218550375520763084171996605884955392280539966128359164412517123736374333037357980012450315674653889005743562108278787626937794700582050739045006068705700137514858411141496432331913648515043675076540314155392295711524255075440433213534228250897829314566538554284228366049069613775085815508822976864036677202107382735605948008004732712092855607739504346823247479739124758461987956182874595342249787789775765872221811831618607464305468252584363155081795913024950904513575198728055674020056898227745086320923087094980516073356928233168006495468319517412927748828182636767963364911598090437125283384921624895781113162889413408356823465643665035105077395100378052935921856923331634450098559635497121594541665064360926451343470562209694592852016282019171165849611657626533722118982189778644916495816991201036557685675633678174414637651022854246270431044018262446140748507449325057103495559876129765477837986395269040471960560638698279267967425504822416285345107508557171617894540143444452268134750261322390425075155442185186783923620459691802485585084341406716290190120708018425943221854934099000385913253214369944245942729592300433969805819953187734917693485516081940181891402172509186587689900984828725522667428509537078006757424117445048242207195446351133981895805980464500903376470585444737126088171827746037970540558417807743583790254267739205401659376892934090339358635088414408145065965983738232784072125454914096323677468765707172360058460620407738507866664135829029876614549163156183205113772206401762089196310849670431259230774533413296699164657994833451050919639065692554846590833348762724277324606586509489676597949840352805730646258739024160046067249281076710725891799938968712808531149347880710991561725142168525828522976803433875261423743138537402304094186782129919364305969187855671202695723896993896925061903346609007275497336524049922084085867512497252814034932492352066687515755391139364479069014823423319768079845873035319356628606077817714273660072060675414629137273137326517548744403199183895998487778284211936005793217512434595857447723293199373304796297617198880971229034588280541485678100058678354726452529616642109395964288632562906716011256319612187412450122203373496606128331148874388250318142504600093844474221656432342954970744886769191811470135316754340819953422656994767855294066691468011666502553860145866553277025877682473119206728496045910771404432394882326706538988873933097314286906059076538713308632549703570528999766698707187352891129179403716285452920930181136883215413596286290902702194947788259432549993545280145149997760830)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [17039707665120274088873382851348301961787216898,302259202175839142352950275,17850382531872038398223483368838152,1274162084155882105240041043937800550814735,310731275904626793197343768,1045415228786829455761797949068030960079902,3892315606715947087957032309791,3922026173857911161597739406369,3892315612915062035000160424994,4708143611087643188536600226204884147925507887962152703011,574732235051562886906487829796541768795130954147632166,1260188561508044655911585185355918483312165798616962088,127614975214273275823576868114226680875,1045417888541014099398050326985730058032172,8564166793420803048093654938728425091928101933,8564177683784798918624673400602329491743904817,8564145010695967387958122796378375657061815352,2139382853850607218198875575353,2228553225847157128277437027386,8564177691761140488618896877114587521797526587,222469064811362123680355397,1881890116753464543982989546573,3773381491076774974134491944015,1045473720985308705425324419182185467090004,299841940706057737695695958,1045473723094946712553538922791255473656919,221260138991747494505649240,162181394238416001906830512773964764251,36749301304219057394785,70160553757177027910473491709818483997734256776291,297422908529473087269966948,2228535091960331296396007838823,31436548886215157978232,160191122354913103394714178018261079172,3783299521305122723869572928646,8564145012689565923378682229689880355033715850,297423793973223808626889867,2228552017807249618943146267822,276872350007501119050224816,89162127092199145417986598714728635054750955607253,2179001773910124906287098074334,193451303023440110635881788,31436512846421143688509,1285033838554064409278150461741879756068160,152370109874884235514584720543080860936445150565697,31436620998791220073794,33208012896797813871939,372358007833314454061356356,259946208121448173377918277,2169098254481609867387779126598,1267801733813949064304158610760,30994017786378045936772819428775241,1045430516531522319109286453182776123921738,85080409446521439331226377345578440011,85080896432375420562882314982115382604,155537363788559827299395370977836668238,295005499630151183516177743,2466273990020326973540907390325,76734430544409790058003468433990717315016251138179983305020794,4468072241212069244,301058835699517911549023617,2476177510334555939558418126210,13470880679266367778733855908855084480144545155,264781763735840319162914203,1267801731894731082500184085922,32321992601750800537017,18986355939303434069415758684755394,93911516579318920854829150519234038344838978770385,706470171562447216413640861789610167044150202883642843,422942282288669825236958433014371420402414192905619376219767477747,276871759909884330202273268,20447016290455841378974566117938678,24339961226686310358480019850040825,310730685608816434491692538,2268127412109646266128876213757,1633506908790618216705683050866465274369535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3788156323519008938198832014074835209065628923956271980226315882404291558046743235910327217935856447665295308703101051507454435580065401530611132478042645984100115620965788122282820843866349248983102733716450516359007661858933701196444371235720246318249570656434741934092509666186023490774183211573396019281685585433903487563692252063603050485155589433433499580341795023241316740175005901567977240437724914718399629227957560176853426935477696678587468549405693495930392245239620816709350321266450181119105702955750675544092047457026123334165076668788410511471892684405662194345578595217244739888224950633965825470369058586856452214933165138459616795383121501023982442319963797242799937346209552856097357992446010866145574126393973779286863714330014271579100409269101053585506479002103019029132829892215536236852886584764408163223790410153277345580239820675983087432425272506358583521053573288814200832795451672393937261307856835745113051351793077031198050244463244225839734171021166535340713482053501863330380668082324119483038675707033446761745404952667664076028327267292388494790825325166770002951010967819787603398636918834100045474564392493341642972637744112570671360664301566696348975799731846790968112806762439709330310876967119444600794860718816418875778670154600062872261740081162794865653837454451909745906321156165897587413535730724816694616946182420639893735897369368688563026064358361325508012537376510891012832659827619454946878042585620799721911088715846879108074411030880959111873754228757219305962774782478816867502262736493072638264254156829496700972487783087196530025015400828417513685959207179184599567889170787447067374669741900975537425916467794520858981530176554216305429022274914525557355866660737292294007210999032914047643532105985960406747141762615491953703191264239109355014903872860993051337584930661959455397158962349995817142060325604043040542377564740893449949031491062894318383972559313509234414903845695661182010210095154061665781841962192879423572095828177751596266030074258859054745223890987665577830625054397037139299342399441153570886776249232471243738119208067829700559897133153923691481266303861227889021443459919192842535406737204964110025863806429752204328399242304764597017735259551102596455562518397142282117877376374865547076588636256474725072504472942570456484939546581385759764487442209318244263554666247879328091563764764550615460504041551935508696623005911614689944090126301378991811035901129905042465618006296300461580856992354129929742664233625303128061825082578492883268450148711380062298723572648202168932454270423342778770184165302944721126083045341909913498795432373310063443178165328754292779056714976024698153477873739542219662963924337974899794107521945893286555448873884390913684565921758892866447818952903816769403950729321726444242317491139076130027263008897487783932070842571057012724889481322095068516515141888387432303198543997401381479395864322762953246082383978142735545827173173066216212387917516802751330890490011024238882999586263417831053983084490296261364663413589611936201048841258541463758958100301508570478909921036514196014107171339735656173376862450453511263682949325447147043148701072079894283848809723564610743837342874156257252554887848878597808716636688018459204493397694539888093974839869599688992357132923972301686601894318195315881633469416211246)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [295005499630151179220850257,232135009168210984311363244,166168672528053819742415013560416147117,301050276302181319259100850,24339961177118580614634365438301876,222469359995293901565761205,93911516579318920449091824344929408750590276966072,2228553225847589487036609435321,25475964284228668315058909844969146,193451303023440098016794299,10385831787681637027841510403774142,3723878398533872699523302987455,10304702164989264179208858186847936,232139436386788674066749121,769332645050321443581399471689805511672012276631901959,2436495720818981294821941745416,276877220794718876200474378,297423793991242609478178571,304677644092602646525286156,2476164204180808097878546814733,10385831803403870842890248682510097,310731571052531972550170386,1361291649078012085359843089529713775875860,151547570192844431518701821428816451353,19960278077684648135623458087245594,3723877190198438969443599292188,5517636525144673884653660936211194272485404757814539196194,2228539928253491229706305443620,227305653713693358209013542,253901431413351854534924072,6302295194155437132684913185977514222439048335733661407020,37339579100173347755822,160191041225274688788032482229255935791,160190554298890186327285439160744154928,3773396000990821726650061559601,2337507670653596796545680414521,379621450331966111025305405,696982703574049205384822085774369082185540,276871021986040802896418631,93911516579318920449091824344929408750586787305288,232141652212086035491198793,372367009952535209028392787,286549217377184074394113876,232141652212138812049332053,232140471224095774313158486,19148496369050663838468216095905623,19067366733056565541563028217403224,275659882268902548737267545,34535655966782994683739,30107680711777067636572,232140471224161745010825053,291386101679608872731809630,284125905177403645358380895,286550103253245176680159072,232136929016888057851680609,232141356775963674126194530,276872349863381510915495779,232141651671449569433360228,475136182460442759760320361,70157743536567735218077127660710665136124384057195,155537931577180436718400016866520471406,149555918818317827650242710361228056431,2357321966164867800048237680496,19067366730638566166198817048106866,152213238994951065304191844542431238003,232140322929415510847559540,19554471382127853062145411762231157,15578713042182089272425761780143990,15578703138661774989383562587150199,19797533475160657814053705651459960,276872349863344127520151417,1285033838554064405650487433075043377485690,151546921036939606610116493107076175739,706470171562447216413640861789610166972085984663345020,18986355939303433889258554485249918,15416493386689754300491601089566591,232135009168210983774361472,160187552244745882390460400270497421185,19797454239743702809986264134227843,295009336624980509334476678,15577900838654786720336648629000071,1128489725072759962748196796578208038122426747088344971,479971886423562783526229900,470300479866645750128580493,489643292980479816923879310,478762960676014545556215695,475136183217170658032097168,70156806872600960560668558248050161642419811587986,2270491568369928514640777886967934911649684,18778272889674375294321554681001848232334661525,127615705291866770207005682755231717271,15577940472081513693895267054524312,127616029850039345594143042645309069209,127616192158830149749253019072460199835,127615705321573701272928588130626443165,127614975214273275823504801724095731614,1125496570611650429681804161941666457480579656724158368,1272161182876387139500201484814552190291458146564478882,137394892213579680765580949833655298956503653586852,34535439787402737391525,422945295297502812305895853666857794222173714777949826668301686701,422945295861559947298255788808446724457767014478795506174968240100,302259054529824556296607718,41524370790155729668914463186447560916963081754182103709039154196666161147,88065867043393562218772770541711175498559729440767]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 14878403941981086202383167416135228982154151214107827037794434725322455821106190479067189422249058288140995475587811400534888851641983482182077597067833922083864022764120738431567118085419633328488587689771479643532746491291705704949012681186913591605782210762269320444325318603229396767524877155624008271937019912426490840599455131538911040984989111068888255242178290982305937423939782362046999589078515068167699073813627472181498928917544463556386496279600790210385938518505059399090851639780205536793713112838618062604325738889405052182261395667955688549866311483923477048275192421798407213011157889936393687860490309720170614324682405574450001248962145750914810240230907964654515592872120545922267035130156125673231856247770109068827326636725989585684642746274942045766390856222051433843276582072241824211577672554587361703401685076862905145093202461961454213378146194911696425818708873075991409813722755372795154387381286976347531594764990310511341052129930681447689707663207710583895532348175398513941831825932941460230776140111941722006855476267431149877731325707556161219385161731114439262461681308837883197691411911325737005131953861201710588801367878330132466676380103269980355061466590766476756047172632033344908700214990870637065183135197819164722402633225282238095358054205175873093294851953785423628929715680779303288048726917616333206996498554287426848380757566862286630684453071286317034714411644871798770921002200218924527008960200660647978869005411283980882383346506995008884021487287937379804275305648339527760508374582604751068468546912134241850327568090594073917219930409053348825649659399650847331633412298920879341624925354826013203646743252963807370495878580808027077853566670067743390138680568938174568657255245736931445300428748577546523879362421790232519580780421096137022535246892561778653229813128475287318215042727123018390333229482694451004255225420163063075373747803282064136628212134903300671775821654600394994160672413909186806839209554773150333266576677716103340850650558844801488523615564660326536367774184464163014165327657737205066366790379733354143557501656064971194420774972854752751796766736105619555500452542230102168662900526341606836522142247988018358949574641431819156756276099011143797977202547174178247546402593264151382806300314653495344199057599037289225176541892652248650351910186504689548324696306188417947828237859260609293290980408559242589239506992140273404125447666901487667489551037960902770588821447513748391652071641152278338925695534041711757624920018030912697929411560806265409985034090961879167572991877148993984419804019252218996858154576178226433827490272884350000388054695894514315227721023901581308914509794958632353376548014581475437367851864363793833116766934966171419857964584665864352693347437547257601221816365695417491263211594932987467147671318102544009068787672648086939280280053355363412656892836748171699193519649883283527802943498380869347658162176854732718713625904848107629092765918597839010118463786654659443758121277939817616995313141397035618695405460939638265654808341407391190675555564481200781237269496353337372118906917984772635914270516449567174072975669294578112757760649948444066524196843404335987126806015352494282786955001176653486391341998643118262626825352449516412842687622498668314317253919861501145241786279345668956)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [160190554338505477690828843303833704497,287758586387105632583096370,769323143817802384361438094473297420697992413647771711,127614163769315770942289491918337087552,1257893368645937798705734522946,2387025271191850134064002111558,77103905656923706592079835640368339018,33945864616762796939345,2387027691404438459362821806162,284125610047548080298367060,16771837428415488374704705790241118760609814615,9367187478373854858789028370464568962913897372063280076890,139216595133461594868590993460864857041003139274870,70157788274191019820771417652012975373599321856120,3783299521305122719464814516346,232140471170105378160515199,33945864616762796939396,276872350151616307126081680,20040922394031845721925721826269340,36454369591613561247902,51628402230519878820208002363193528357386405600130529884412075,24339961197672090489566136931358894,34536232493511633541404,232140471224124361615481118,2278051485786518513479669782816,1312278360575407273310472481599667226155302,1125496570611650429681560773026423375539460013047945512,272037975092747905303877932,10036380809073785635731166581717675056576862513,1938474340558784110688535874320283033803060,18580588895314337353836856132770101,769324606791316120956731100574146170270662959492798847,137389718092242484092106246130551657056137423133059,10750244246118282175332815999264336001076566412,162185370066125327062785836501350488464,304677643984516255468394900,3525783811222792122172045400469,88066000864200967174638622512568631867370104068517,291386101679666081696848295,19554580365589830831756183861205421,282921849910760229281208751,297423793991242603572074928,142243623378374543142021697936866417073,257529536695482281176865203,10036337252264988634854039911206729518101436856,85080896432375420562972393574148479417,152212184289844637297502894512967915964,574732601542172836365763706363120537214392460075375053,3050424504739119251528302041551,28337495925805704813009,284125167235591924536383955,1125496570611650429681804161941666457336446873509337557,232137667174925385668237782,84046380527335991582169323921446143482362616355304,19797533475160510240076926719236587,162184477570773288781391506868415764973,310731275904626793197345262,310730685608816434491693551,2476164203737996115334505765360,127621141819553427879112864575088105969,2268138293475400806665931463157,6302382017585882367739448812888268737836174041090622790134,3763492480381408793662777596408,291384920799777601788942841,85080896432379053391773967959612070396,15578703138660741899613860349221373,153836785633552338595481368313203176173589721553407]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3928881069788569006471092318287108370199959024978906012422578307947264247927095989676450179950612493115453637712532113276617827908489617573187185824606952803665071972693074035061841598497553255930858353493539053178142409451449267311791082815411012602142013668211052797481732724179418080039017602040178449291788994720893640991984340409538826131538726586992128712591072326841276419277830861984089519576172531016094024866939018935539255644084112207021587728893348172836126335152021500055043116147301263975726499746003879814012028811195025814306751435120895258067872674727695580922626448646472998256579474005098246198269923298727954063631228123905220242921179370749618713214618302651961574276008770085146519000476128223990844388270616170426864185931847270716690806579404683533690981767405668595695985004099497803682391923952545696651588959577286592261744613089534781390409326373636348541686521343402161915578454819240701718853944785418404244806628665906023437742013892932103865432923926857171717016923500065142385534658000555251675047994971378609018811495907043392284644563204320232267848820062466139590197116357670354705872502755053345627443593059161669392976624684442524560473340986644599049045727750673219289849875391937113684712802826368538756271901255344377151805547651721385857907322521971325119971698276749413760824359620476053001997303424347115581165717652054078002606489741282917962191730843113486384559150949598435910074527421145990155017911487798863124368870802278965626439307660198183980261992297989070476374692861675818528537723264571730428131972762911787655276973042001294856156057279718062880338131057788284610607184039674930970401114239596919803981289338937198443083390066196893712649340838405779191313991049759229540797869128633105333539204990067731611097937471141288440719445752333091568990591150730545561985664737718925887373710527473969286566165817234703225857054103622645914029029737853893217813364025314915056915747747605096057861552393966001754486004585404284113798817309842058929037468360504290289648646007304464257823936587970934453215683913809096772418087500273352974388880356454032639364990492338624075086225614217309960901975376067489024248622649939328306187761588815668291813843463381298897999589502551622285923461117868321374411907403413949065398867640481724124084070261087679942654603799667727235927082379073135213490734556146239117551049643826275299240897803648759168628814254178180297201571513697751397991570380170425202180442419490020185107717142239305944058837401955584660756064527370250577766522557311374819218011590053612505251923549250994636602450479988911397188061163897789665471767337103439923907456767406235668827986894096405377703272107463989495778700799950782597329025818299996990052057957244981385487437963116447669633520450889158902501162140238726883449673204121382002120014060400651247217624570300881476732183430807590701823477322727913887917548599738666672046187462179129165897115022140836850334768756122361973631756748703726578401141921178016471848403030770044880743729292866742838175804520989541887127423680184197562633010229577416539085417797920870078506962025452921210295538705387181615030741684978709)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [236630168525242201011784164345737681411,272039156062756743654939140,310728914865500546450594309,288967954928503244934093318,286549217142820971910404616,310731571052531972550171146,310730685608816434491693582,272039155828466208938662415,20528096412485771998985362654370320,2347411190672353503639511243281,2327604146206774641489642265106,2287990064949570415098832362006,310731275904626793197345305,19148862829531488837907440046447131,1225144141976028739174361848069229215357468,310731275904626793197345309,281713514260855157166184996,18824344281914887105900260024654386,2060125676673878196547737524787,137389718092242484091987399051076982108824742402614,1339502943121999288230386997679191204731447,2069066346960383416241683687847429981346362,3109858921414632362676747082299,1176419675015573898698140611532091278483875709607025213,10385831779219303918521697246157374,15578742755162507074169944195603007,163511271310933197108482555917449042496,18662085013552287127045514213726786,310727143239333995910011459,1260188561508044662557806244402517742809950662587357773,10348792708290509262703721594113902437301918287,430395450176852902573906516,93911516579318919556606326247573292608812427287178,2292269639852828987608914107501561836247698,93911516579318921503866255417644818175636591123100,275659882268902551153187485,93911516579321580122117104497046662916849590901518,93911516579318920449091824344929408750589203225413,93912497991782728273780303066994711686380170550087,769323145022069847670390644759812119937047418511858525,422940675350706392403553587087085808755458354317566771381748931504,51628573980782551867592818732481975503193527305831669197741020,93911516579318920449091824344929408840752109493240,769323144843663886082145659627526373755860526464015355,769323144620656434096839428212169191029376911404211197,1339484998544056203955803750329929358220287]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 48556050698318093120243767962080281886568583078855886761634966647018098625181022556512290530341291192784813753165857201660500302253457013615287502988319017844573232840941853349030016735571753638626405700513891355063886083816122684241652016046873318890014962241018646315221547456767055151663143196506012191480389088988700165166562523548126938231352770820566645812798966368852934051158937313932752106516107679978927622677467999455595921186858883242303709461888409241965364593644167204406976864277952518827384810738333188443555992989125879748510521275757103905657399651181025614639537169302192853551773888859755865372420180041037569072915738765784370471894350069542384319537083141181756826823297001853894134406502993945795849753334068381492299165836647594735665312727293540932878797109388267679672159291755989525252396892098557950454315588531532777423688914281393814124397842938260423768498811604833288165511439057865792114330202272781900371686810212743162497502711120555701694346791341281107990959551270217690497224857920080946420674350439417635010795403671920943841154552445860620336256596685298583203748058852010252020986203356968847126750906030833227849993938972337984737006484836814731196333186284681391923228635776123999297471852222081131902910436140852687505177385540596047668918068350760812056058219530076042724873956646057239176445062678904073669480233853591361741993575708261230881730504186768397247975172521225839677358866305548089599596917736800779954529379145500506871719283960374281036941193276110590232162233346528284457406978220729000241792289290171435261488512878508179968787922983574865922155491242119507712985485322057968049663118465577528049261777189685042234896685345891174962246753620380606617179986943499770646107535357525017208494436245295302143307682307939572852436041548768409993621342865295276524238809192761089894771039583127773822623089054938863122251276569624290304103151997874568515329322183362335576367296077407686179918255822709627553322118465856580533520948106970695804117041301830883319719728068956678401267953261246746187897595017982229223728189372774142998263778870891088875214480253945053223601301278159529043767968525029858124287640009963308149117152836684843542770444061486353259388357649856432438872416713975386966660817024691248406775598401716848859344850055658142703467006826146709114112956312165938145781727559313461550301890279788967927937775196307825561426019704224242519656927800338739228490442022196342817066332273997082455084181980169482470500465232218880649622520999512970822036242550992712256906934482535497286022058684490819864564287872002414529780101730243783173890974542837461849243996731925868236899746874227712292503476489927376581245215692100058438654776483790976756748817602176420894838897836302280373267829424861090789701857434972363729223620630328306755423165354059064343414221140546499590185965068222512244834741780237281985498398303045098234338310719952236663791606099383300215456338980323720511009790469155556141096793269021425075312364361647881503650501647898259774768703174)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [769323143817802384360383300227928750178668216919039159,18580588902568777445043960794193090,33832327020622881808973414771334344,769323143817780596318797926111319174679308011285290189,769323143817780596318797926111319175237815942293789902,769323143817780596318797926093178203529071107970145488,42076510453459102103399312824793684206738563360348496930248273511646010582,628634369298931227982018424847574860749020590847280243006604877015,15578742755163392517975642207558877,1246936172300125031148315605179259645074749,1361286332165999206117646693102463546170692,3525783811222792130969212165445,11463808176186391656380860896306905206222003577,310727143239329597863501178,10214928333444230850560944279856010396712705404,769323143817639010272835833270087732360190612135517586,769323143817780600971988377026598732359898507427225008,1047148401221524783293759807172225588631246761826074847950575370163877993866325277334899564031]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 43966601050660167991657136031629783044604930362241455282638152618074352299820105451472884372043820046806353309001508510171293049064275433070336568788914787157107109550043731874605121749215502467017080102942371766245932622462774939959465941171101419413598777493857816631418821360390177479287048403276591617981089096795133929946316052940842813497584037456698171219297997807301219839130831099830252462117507004990189163137865635803287334862529522843616529829621567627290509316167152781940284992013032862582856302837785075696040277152186312924125677769101501947762868988763097531510703342152638442917634282960709236557947137166424166180997990264418125472201837966248787904640554085915840170204411914934285202888405512703325366095406877551044299795614408641630849123244986726333299439300991430051795498281550526677801361231967673739312246969931821774694116872178252670747514249917285077448640728785967838225524390662342550534878978192361209126315448799583029500637025358996853240311138073629161725427958952427928555053244773202773021565796016777617937408811708470398048246810497779077576577598703036047704835741127599866739893712518015894027089198552746517036238791397067334680399417831805743170342694950434882277172572520087197059763395564694214211258948512966835048134736984503281123370309953758278462674245689808918839034972854041047383545782435879461886978300668168200008733716019191832001142543588634175530276987564237007838316008741713592890442915371650946497642309507399199498183102166528092071294458550920650045162428761942325406370135528756648866525164353734007681792153656972492270795639288292548503154500339760409184370405517532995354337666907361473898021747725112849040158727859880437506933065933200838697750818321765338219792340413218744325385379014531714715149030363734276100270120421424578971091009358348406098989507019493464691938157991756164434774011759540248556935976264500121156652981611186311748222804340539516060360588105914832777208931766928428075157533494220399152962149115187038874170676712866163807083762614334465955427593624167372259220369165588202013589798999352385705717976643734249220802910086732192267477734501688351797603937312994125926231608086950369264364408146137038365807019204080941720673594609682741879747970839120722929394948802115496257351697683548167962346126295779024551272211004084429138094220561966499444045713739716405512054370475945046149225259992724971905964300787826248322716352080602040902816538265753721895422700077444882938379971993976492542849292407554785511107952624463526281436551685538069318697672917295928734382267359404117818261323990920425812313285045296699399497714673961840092636462945251006113741656799371807253583859996766327953071998458733175697758409450400761030708191308186911287911454424421436163209192496195050935611841374871060483019409699924033345033830591227291277156770738541477261825690402606116663905904586918796208651272743921918675586306802775568813992)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1399390646507127887741804308631214013849217]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 130 s7 7680 (Replay.Compact.unpack 130 7680 55457629466867065025145366493740820444550370592885464324604407987350881235937874246580701108583894448515753145790167759201236996482109954386730508979077778521547774224419718649285358961201478372350511684457135573322200894306481091540415001085992457401633087571289963428026173336758510249147685346441482848586096849747281799618652297645015115713511640404164406686568800796903518391306304658817302466269900822009583484442629877838384375996736123120605237908531420668169330661053425257067686547886645349803669047596829935297701366034920250405458207495037763092846688248460011962208920689793027355167515160953341805596259305685241255961684690257843718428900651154284557586085279488338657067680752)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611680761978598201049674244388415627277982710829678592 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))) 7809
  rw [show get s8 7809 = 231584178528552284187732611680761978598201049674244388415627277982710829678592 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have bit9 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284187732611680761978598201049674244388415627277982710829678592 : Nat).testBit i → i=41 ∨ i=64 ∨ i=112 ∨ i=153 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611680761978598201049674244388415627277982710829678592 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611680761978598201049674244388415627277982710829678592 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611680761978598201049674244388415627277982710829678592 : Nat).testBit i.val → i.val=41 ∨ i.val=64 ∨ i.val=112 ∨ i.val=153 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
