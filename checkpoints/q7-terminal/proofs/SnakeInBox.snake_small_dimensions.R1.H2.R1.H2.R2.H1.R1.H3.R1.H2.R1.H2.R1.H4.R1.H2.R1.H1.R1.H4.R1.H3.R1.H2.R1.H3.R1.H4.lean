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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 7379454313395251101828)))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740957888517)) (.fork (leaf 42334217674757) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136398098442))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 18143082815497) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 114908697043081) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 116008611373187) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46732801122323))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 47830836371475)))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 18143619751945)))) (.fork (.fork (leaf 48930482233365) (leaf 48930482233353)) (.fork (leaf 101715094462601) (.fork (leaf 119307280507017) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 101715631349909) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437673615379)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (.fork (leaf 120407060603027) (leaf 120409073885339))))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 8043618172539877081226)))) (.fork (.fork (leaf 1286173) (leaf 18143888236565)) (.fork (leaf 18143888236557) (.fork (leaf 18143888187405) (leaf 85837127663780156267462668)))))) (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 103914654638235)) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 121506840682637))))) (.fork (.fork (.fork (leaf 103914386137229) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 34636831121435) (leaf 52229017165851)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572064459407374))) (.fork (.fork (leaf 105014166282395) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 123705863954589))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 1335331)) (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 54428443107331)))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 8338730055520019054755)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 99517413499043)))) (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (.fork (leaf 56628003282983) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005338427555)) (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 57727649128485) (.fork (leaf 57727649128457) (leaf 89462576903014139050622984)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291))))) (.fork (.fork (.fork (leaf 58827831894059) (leaf 58827831861283)) (.fork (leaf 90068884478223274941366282) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635)))))) (.fork (.fork (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 26941055131685) (.fork (leaf 59926672416811) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 33538393350181) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 103915460059301) (leaf 95119232770189)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303739125925) (leaf 130304812884139)) (.fork (leaf 130303739125901) (leaf 97318390243469))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130304812884109) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))))) (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (leaf 61026184060971) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 97318524510375) (leaf 97318524510351)) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971431) (leaf 105015105904783)) (.fork (leaf 131403384971407) (.fork (leaf 131403384938639) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 35737416605737)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 132503030849681) (leaf 132503030833297)) (.fork (leaf 8855301943827497287824) (.fork (leaf 1466419) (leaf 63225610018867))))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667)))))) (.fork (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 101716973625493) (.fork (leaf 103915996881045) (leaf 134702322458773)))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 105015777091735) (leaf 135801968320663))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 136901614297241) (leaf 136901614280857))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 105016045559963)) (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 7010609527555859234970)))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (leaf 68723839311931))) (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 68723570860077) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570810909) (leaf 103916399665325)) (.fork (leaf 103916399665309) (.fork (leaf 139100906021045) (leaf 103916399599773)))))) (.fork (.fork (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905971869)))) (.fork (.fork (leaf 139100905906333) (leaf 9298023808194401697964)) (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 35738356244511))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576082975)))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (.fork (leaf 105015911309487) (leaf 105015911309471)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 9371810785588751483038))))) (.fork (.fork (.fork (leaf 35738356162593) (leaf 35738221944865)) (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (.fork (leaf 1613893) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 6912925767)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527))))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57729259986953)))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 7181279307) (leaf 5167996939)))) (.fork (.fork (leaf 7181393995) (leaf 7181262859)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 59928551710789)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 59928551710733)))) (.fork (.fork (leaf 114912724082885) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 101553901350691461298487368) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 8855378520966094717072)) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51132995625029) (.fork (leaf 51132995624981) (leaf 51133264076869)))) (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 51132995510293) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 121510330785989) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 48934106587207) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865737)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635)))))) (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693)))) (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 121510733455517) (leaf 139103053766813))) (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195735) (leaf 140202833862875)))))) (.fork (.fork (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612319))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018337))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 141302345490653)) (.fork (leaf 123710025179345) (.fork (leaf 141302345490649) (leaf 141302345490641)))) (.fork (.fork (leaf 141302345490593) (leaf 141302345474265)) (.fork (leaf 141302345474209) (.fork (leaf 141302345441489) (leaf 141302345441441)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141302345375905) (leaf 8302034753247350751392)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 1876069)) (.fork (leaf 59930430971941) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307497681061) (leaf 125909316706469)))))) (.fork (.fork (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 65428391780423) (leaf 61029808136231)))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 127008828350631) (leaf 131407143297191)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66527500754985))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930565173323) (.fork (leaf 59930564976683) (leaf 61030076604459)))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))))) (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (.fork (leaf 132507192090799) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 131407411994799) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762097385646) (.fork (leaf 9372022478413690945710) (leaf 141303419363565)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192107185) (leaf 141303419347177)) (.fork (leaf 132507057856689) (leaf 141303419347153))) (.fork (.fork (leaf 141303419314385) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))))) (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))) (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661)))))) (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 2039929) (leaf 66528440295513)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956283625) (leaf 141303956185305))) (.fork (.fork (leaf 141303956185273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459))))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371)))))) (.fork (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 68727732019293) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358985919) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (.fork (leaf 141304359002337) (leaf 141304358969585)))) (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224686305)))))) (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3522821) (leaf 3547567)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3211529) (leaf 3227913))) (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3162383) (.fork (leaf 3457297) (leaf 3358995))))) (.fork (.fork (.fork (leaf 3490067) (leaf 3178773)) (.fork (leaf 3195157) (.fork (leaf 3277077) (leaf 3162395)))) (.fork (.fork (leaf 3195163) (leaf 3277083)) (.fork (leaf 3326235) (.fork (leaf 3490077) (leaf 3359007)))))) (.fork (.fork (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3211553) (leaf 3244321))) (.fork (.fork (leaf 3293473) (leaf 3211559)) (.fork (leaf 3227943) (.fork (leaf 3309863) (leaf 3408169))))) (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3309867)))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359035))))) (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3522881) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3178833)))) (.fork (.fork (leaf 3490133) (leaf 3178841)) (.fork (leaf 3211609) (.fork (leaf 3227993) (leaf 3277145)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178845) (leaf 3195229)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3514795) (leaf 3391845))))) (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (.fork (leaf 3178861) (leaf 3195245)))) (.fork (.fork (leaf 3244397) (leaf 3309933)) (.fork (leaf 3342701) (.fork (leaf 3211631) (leaf 3244399)))))) (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3342703) (.fork (leaf 3482023) (leaf 3359091)))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3473785) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 90119) (leaf 1138695))))) (.fork (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10603446279)))) (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302)))))) (.fork (.fork (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172))))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319)))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12482723851)) (.fork (leaf 12483387450) (.fork (leaf 647179) (leaf 1695755)))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 15301640203) (leaf 15301959780)))))) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 86871082516496))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 102264245534736) (leaf 9664323600)))) (.fork (.fork (leaf 13892714512) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 125354929586206) (leaf 131951999451166))))) (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 125355869110316)))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 98967723868206) (leaf 102266258800686)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 102266661453876) (leaf 12080242740)) (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 125356405981236)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (.fork (leaf 125356808634426) (leaf 131953878499386))))) (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 3, 15] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 23, 51] (by decide)),⟨(m.upC 19 0 [23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 31] (by decide)),⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [30, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [37, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.upC 36 0 [52, 4] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 45, 33] (by decide)),⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 40, 34] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 1 [46, 45, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 63, 15] (by decide)),⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 48, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [60, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 1 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),(m.bitC 3 2 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩,⟨(m.bitC 6 0 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 1 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 12 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 15 1 (by decide)),(m.bitC 15 2 (by decide))⟩⟩,⟨⟨(m.bitC 15 4 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),⟨(m.bitC 43 2 (by decide)),(m.bitC 43 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.bitC 53 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 53 5 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,81366276542480,46182978195473,151736094461970,81369497767955,151738241945620,310099059052565,327691245096982,362875617185815,433244361363480,327692318838809,362876690927642,362878838411291,433247582588956,433251877556253,50583172648992,59379265671201,332092513292322,340888606314531,464033908625444,464034445496357,464035519238182,94567933251623,94568470122536,217713772433449,367281180872746,376077273894955,499222576205868,376077810765869,19596021806,27651706927,23354118192,27649085489,55572729907,57720213556,62015180853,53959954486,57720410167,62015377464,62015639609,57718050874,62013018171,195732667797565,230917039886398,230921334984767,195732665831488,230917037920321,459649822396482,477242008440899,512426380529732,442056560644165,512428528144454,459649820430407,512430675628104,477242006474825,512426378563658,28725121099,20669894732,28725579853,28722958414,398961164933269543421546576,55572861009,58794086482,63089053779,55033827412,58794152021,63089119318,63089512535,63086891096,34536232497912903700570,178141553659995,239714206650460,169343313154141,239718501879902,239714204815455,459650896138336,486039175204961,521223547293794,450852653797475,486039173369956,521223545458789,21745864807,25503961193,29798928491,21206896749,56109797487,59867893873,64162861171,55570829429,32174977212080062009462,195736426352759,208931102888056,195736424386681,477245765030010,490439906529403,208932176760956,204533591281789,208931637792894,490441517404287,486042933760128,490440980271233,490440978436226,481642737930371,244119770468484,230925091967109,261713567125638,244119231500423,525629111111816,543221297156233,512434432610442,508035312357515,525628572143756,244120844341389,239722260697230,239722258862223,244120305373328,552018464051345,521231599505554,525629646016659,31947657364,33021399189,31410196630,31408623767,33021464728,31947067545,31946543258,31945494683,33020809372,33020285085,33019236510,26576785567,3664450022650534889795930886304,66311590049,67385331874,65774129315,65773605028,65772556453,67385397414,66311000231,66310475944,66309427369,67384742058,67384217771,67383169196,60941766829,60940718254,56645750959,302267762492004626020765872,274910391472305,266113224183986,266113223659699,266113222611124,274909317206197,274909316681910,274909315633335,257312835670200,257312834621625,257308539654330,556419732115643,547622564827324,547622564303037,547622563254462,556418657849535,556418657325248,556418656276673,538822176313538,538822175264963,538817880297668,279308438048965,266113761120454,266113760596167,279307900653768,279307900129481,547623101763786,547623101239499,547623100190924,560817241297101,560817239724238,543220758712527,543216463745232,279309511921873,274910928015570,274910927491283,274910926442708,279308974526677,279308974002390,279308972953815,270508584964312,270504289997017,556420268658906,556420268134619,556420267086044,560818315170013,560818314645726,560818313597151,552017925607648,552013630640353,218839483159155665702949092,4107749085576597734,30507002302834934255472677865918695,379611858025047785011482857,2317670402008590994683928187116,3723878398533908715133967536366,290175845748689986590642415,33946116849130403926258,35421892403824187412725,295012731564574974149791991,2416686261896018120986900336888,2505885644570463920013420826873,2525699939344351588941450088699,25962752021863400147132925538177276,25962752021863252519119547878772989,218841106616742743149580544,2476109802223759511185823535363,27451673835331179581702,394127675786517427570020617,295005647204103767823323404,311907879299243541086212366,23909610725211147211023,2416152849,4026765587,6174249236,10469216533,36780085527,38390698265,40538181915,44833149213,3490025759,4026896673,7248122147,11543089445,37853958439,38390829353,41612054827,45907022125,120960507810094,129756600832303,116561923903792,116561923379505,129756063437106,129756062912819,402469848453428,411265941475637,398071264547126,398071264022839,411266478346552,402469311058233,402469310533946,411265404080443,411265403556156,391704363136410020340699453,31289353326164871090494,394124871286943072905269568,33945864629959086248257,200133935993154,472847183614275,481643276636484,468448598135109,481643813507398,472846644646215,481642737668424,226526510551369,235322603573578,222127925072203,508035851194700,516831944216909,503637265715534,508035312226640,2525699939344351588937154597202,2337514919485463383937099796821,101210296663,2476167837747515523381427867992,110874169689,86178107738,379619974628471217820340572,257527913381994995692802398,2079954478262363281442927645023,2079965361398734984301899256160,276870726549865660946780514,111947714915,86177911141,110337102182,111947911527,110876397928,3050432971794649084212494340457,139587144321126226558567657786004550357399794487658,3733767402735228284338795843950,114094936431,4209126706414113260082641113456,25475964284228668315065503156441459,461828554846805744978694517,461828554846755158853521783,473913975381508598435877240,494455678061052546466845050,115708039547,2367220645020199975997378335107,2060145022143449308805405741444,117296390357397353511685126152612004619517305622917,2476152119350389026202514690438,2476152119350389026210031047047,2476177510334592010144664064392,113021456777,3050424500902124420003460845964,116243075469,301056917940763964056211855,291385511383846930658562451,36750364204313750999445,228513546299462681098326423,461828554846805749273661849,295010370147117758516138395,85080409585223917500413821525277938076,278084965896596592349352350,2228553225847193157073919119776,33650536567599694778785,3268312835528038054057002471843,291386101679666085457367461,3060342529211794655077981491622,85080896343200216257398988732896514474,110339330475,102823137708,113023685039,102284235184,2436495720376259463441191375281,297423793991242605182685618,28042366043830084112820,229723062631056051436032437,30550979072081988686264,102284431801,3773395991840173693419877044666,696981374102783336584288512231770890441147,30551231273664879989182,110337495487,696979375635865440794415236090395668844993,478750269027835068952154562,484784271504135513069195716,272040926355635695628194245,3819501137640591815,27747218134252147839435,3783299521305122794240196153804,2466236504464184582819367490003,470287788290532664729211349,1812540086078109516275227169238,105505984983,8600633083084023788327799076557273,470277161668759962972721626,67797605706495997883648211980384342494,664302963572076130396118206641637491347938,102283776483,1992894264339822927009259099388007521128935,302266581756288517379789288,105505788393,461828407236833154376339948,3763492480381354750471275680239,308312980858972846821282289,10304702164991478401066422056653298,2060125676083438264403349377523,302259497323744320362975732,301056475002715806500065782,10304702166201142054406405964435962,3050424501049752422387882791419,111950074364,102284038653,3773381483992414502928971338238,696981374102783336583550588416830081208831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1267818744045144328572238022237800851726227667666594367368176113074237544931506012728548715136713487543592918905649537271888273301699604132251105075912386139376068596584140944715550927708139485471955441088911350084934870953203217709066338203976005875837202035968783076347146021726628620355025555877234232161800763666401438234287645297084339301285029623459730101206708794176350207995903422090736221402379761572400487652094547077192085401665833850383169639568334658949835642822099028195395031802934406650330939462222049370302546687752073511090427188532835435304528951542208549737989496106567498830664253931191063987828874054872644492870837484186472518641157483325539409538599477504665891051292463025995573361591591843870832445679929357280274171460493781322524025752368582511763251987350815024240973255793299004074778309673273118596536677767349099775468843194050913875868070002616377212743145363091461925732944716400194129110023082605250968572957574569792217341194172104726800143485020852029954201701855093031983360423347447880095716453892295444557604391135746366198814516059747308109563987793999459431530018254743880798165282839805816365462682729772009128385708165332676108024854654357997437505075029122026777782490884200719292581571225590878397600117841056602117538593745156307831484237830268426140010426833150898288459076858803167987425315402259579786290101301811070832363525154486770929556120885435661172766036578789323822263053319846421779305090316674662688132815468224263545062541703407139452375988050661410764544904194204971436995834619604984770382963225650313818959569729640351052019741007325195851100728379829525447136043785960552959954966461440285103670770795699092160145981522220924998948597231156940925850419460762700596006758291766710657688171337330638390581055519913645629957141217562783188510220813679892577142511570239120045827481348268411511354411537324602029870218039814417577447268629650347216025902565004427176715326135916668202029603776963812222014642462849799235090326538335847201108887087569575081418409040080295943895365643039226934279789553820952979422059119803836902867515039185574907169995883951211252013789545499315127352652998759856192790762011375531477257478875354136241752906215087779340979228609572728320722179941003707808851604410444110305804647005346850021321750976148891295967224078786372639005186951544231254419929225118456056097193636120631188169392281912761513496649637568618690200792844882478103546489486409673269376356124034271984919492830882577881020176825796033333539696973765140744905509274751818822159685679271233312858647311594569351000803138169069856235622649138257926237612832890864783551808000991087401933782515835618592271718639311841679931818133696700133104546825976154462011814417362883914854291877996186508113100310868138394216604926644040159216320827113658285816486531634004635718430758456426411906971660270895871798174920441492200206684196678945500010987687569976091432345619156553516395417185810831357671394873991803316545548758226101551857794669743475796738867285563123481243114409548643221038803941690867143874219458127079186235384125775455462616865470761442452612651828247748988420374749245448959759606676790893404861475852390882366464856008758145685731549123485615993340882543334184897190642851981187292655179908644872187897107333425045453088870731656825684720033705311709075398699471331643718540737167693740980907049623942545239393352617855096468533795392806600250079025449420045150123072376070981233151949678973834285776411204714614661969314126423613129016298161166087232520939603075656180556149418242990900111748934457473612967810185048638572025073066776900768289620821917444057250344530017972867101329890219469149611014702095349760760087903288594672402888509581763077979547601174115394338793703992651686967255568260229121099281049462424887474365687492341856705106767458861858328089957150067690439908093945250624122827630470932084258437141159921527783180537005306897589095130246177535292618989029293411868289677009080707572452563628065225854430767558231932831226513724171383499664012297518771655287171588723034727216892304000336725328230991022883393656172005325485708082501823185763391601392921748601904786732469701202664519042338604944217865031813259529970616268859481374006416428737588454533109447747387924796994351489558065922961188304527391679826417712164985276203010)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4119932157671932372313973199360,3525797111177821447951515521539,37634727005355653272068,284125610047548079492993542,299846811385288063056613895,295012731672674566863458824,3723878399419406515654096589321,10385831768338971542009828030419467,1881880445346907620353327534604,299841497570000761255694862,46773449806549502104435078530350984275945695023635,2079960525695456527984223687188,696982703330274003277621201394617241899543,2466266734841771506305476989465,302259054529800367040696858,297430878405763610013012507,3050428136091370625695795515935,3773381483992360453135567819296,3169281252668854067275066937889,2436495720376259463441191572002,36749283289814641971750,302259202175839138057359913,308303093296051949375623723,37634654943360616010284,114094805549,696981374102783336584288512231770889916976,3763492480381408740881655829041,302266581756288516842918450,3050406367162458202950262493748,33650104160455031427638,2476152119350389026202514788920,36602664210315653419578,4120019211105230444888229417533,301058836456188620449813055,84416119848346442007584596206913098308,70456386216624323759461067773664432719,3729382946277003859,372358007887384040822149717,388074043542374220093330006,461828554846790351815905880,3050356800613450082208637424218,3783298311641415349487571767901,30830520495764186554687255288386143,116242420320,3773371812585659403319759999586,479948568225676996370371173,30506011848043778176238361639555697,70452816175774495827795735522111001206,250275687080264684822008443,101210690172,2047288275396462272596912771779483372622465,301058098532408864549933702,24989077512599129068293976579412615,30551104963943676744337,479958604479581744309408412,400169500385016218778800797,70457359891139638563532955323616924320,110873776814,86177714863,301055737186998254549373617,696975387951878086046353748768250269405874,116242682547,3773381483992360453135567295156,3119763659362643182769737044661,1938453072505124126963317885607733932200631,3733752895034952956850417570488,308312981777792938081489593,302259497341767518455141050,24502240263406274219370601326875323,3733752895034952956850416652988,2416735828444972180940004954813,295005647204108173386584766,115168154303,253228318989209752806616308309103350470,2436488466673677722497690833607,691534197451419366315262964140858274222794,195868859424670205243167435,227305210955793596409877196,303466651661380148934578893,3723878398533908723922275439311,3723878398533908688737902826194,116242879187,2179035628556287330485604750047,3109858930269051490465220039393,3763492480676610742045980365538,2416716485631858351272060949220,2436495720376259463445486867173,696982703574088768684406086027454928884463,115169989360,84567298801,379621450313938518376616690,696981374102783336583550534367036677165811,295009779797257591102018293,25962752021863695313052498836361975,3109852876785534289533020738296,9367738247823555503598480029703544266689314613725429207861,2337507665930509660763399033666,11463955200103110692122944251656466346146042769,2436488466673677724694029636498,253892933046530587658666959617190630291,102821303188,696982703330828645146361929322973008728984,696979375635865440794415236090395400508314,3783299521305122770042350048155,3763492480381408725488492254108,2069166696128345225447508863902661367042974,213351479155282403686396023352931914660,3109780340941191465814249509797,3763492480381300654491941311399,25962752096817538850997489246409641,111947453354,86177649579,3179160593728676871368181158828,162184964378319173067663356096038966189,113021064110,86177518511,3179155757435102593695072129968,2416681425749963730719318250417,769333010425812441415517002750210400171093336450438105,20852595154266096264089673712276442,51629064367376429220461899356804416156195359174348777718846455,2050222156358009676146361766906,252573766096573770605966736285329396735]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 969868939235197290238283670082507382993622929034564032533542826445653464676561582093151881109252372381006627851681776314535675012361060316886639579988326748716055536237735392236177535930141934168674163794994798544889274234182810096860618739066482423252295477094387081302649009146608802294844615996429195954282562990104659865575500983977269709369902152944599944365800173170941016325097599070912781357423340408804106358894705447759473064619472549855663679906598657548145158239207944128492818731189978248982408157602487106674865527793595589706560852350220087387012708879140675778630317151363594368208728562571343874528938012879875692531393976272142474669700426097897685733215969300795014791424132121627311274510792148873090951323889618807783069680554893663327692449703025404509342743803209602243977502207751243910035784425457776089049943347952053233393416132770984277289677294003927308115725459430948958349465941628477339965170062734084688693991335008957390253953272148564160790797328626670747690046617035348186537354024689627885190330860504696420841297707219359770106999549061712497303563295420205743010846306202086419948477349055480755509109342418236016118713196262714769417744645065911650022923403417062271763626281186202332850552984922159661618870611695321150991626895964169209096796102767326485423197024318361621717137892315185749916716497152903942062092590282135419779073883504825965670234626359300606998075801335000046081675541597534436086451716991689527687312527293342878217243377362252690179928313730303857176345275788471362718832516507814376053777540922049943335975493200337258618628760666608014446598251511858992820284245200029872847897971901486420572430254687327629376808939011268964182245005476586546917226219861131206255208926848048970828981843532816251030783053737724094732616159827555276287001238731990650104319690381442139604291180084715931173939311396351468197823381391991440137072041930847229404749102929215812885674000857121336423007509647885793648875493472834912849088067614332956221771342416501460132610416779136640253788508967391600148916063974022292415893013645319082294978641311736450189635443895358427352727186596362027293855504328164336650072105594713241988954687783695703256239232208682655981260815124713753961258505929717741620543231369986314310563384939706424578785523694558286166318227857440792590641571520691485066698347693863044827599247330095392539749062867867327540047613347397946904882149362678387283269763634255819864421267868834547293328177249036966600006155050107039900348223683860329645803344960565424048160850368121459104810965070542435503551821153747558722763917923791693188995802147063506724479438830416367841816854563502508146721025416651249934176950079553233022291566682918112880884584234181579628353060842954783052712941470355126759917605258677829821354006527962677737185646988261542766402728178151352736137764631282119563225570775669811881695686530069404433538759630886112022459734939247245294513488350732525193392883037966846972338799006618628813101064606449417114170006411804763039743676116570102478964719997389668726576697496076588499333684065296615610468983113992246196245699023329484594693968543395389530221573624334401315778892449418667271605079437411128483123224038163122822064234378770792781205480535485179914546655177232724897462809968671338143666)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36749337333016075899949,67798417171261757632956485501488141362,257527470516024240295744666,2079965361398698948907810526425,4209121870120538982411681273137,3050424501787622185336264856882,33650104151658132510004,305885979580639835958940981,305885979562621034839184694,114094019895,110873253176,10304662483201962970547870919431482,295005647186089369313842491,2931607651213767676365062214972,302259497341767517918795069,2476107384224474260752938898750,305885979634683029876970816,302259202175810550217938242,25962752021863695240977312612128067,461828554846790343225611588,2416716485041508486718147040581,1822468994867658184605565195590,1399390647724072463960904534068049359443275,2941500285440398148687665567052,696967412583903376551116235834102146798925,24015571418791378817272311907095887,3723878399419406482655862363472,2436488466673677744486849549649,372366714822651027402134866,372367305118461386107786579,3733781910583041515824864040276,4288379048182891878979671692630,25962752021863695313052503131985239,2505862675569808703868814103896,305895129976429694563030362,422944090486426177749676333424700931074983694342055571834044454237,34831632655246777521503,3050424501049698372594478257505,111949288802,2466271563903663596975080740195,3624823851101936661010415195492,696981374102783355927101626065837685216614,83086648750900355681845256572353123688,2347400303698572666690706478442,287123632921345234632269049637967238509,84416120135595684984141948115236296055,489630011036498777707058553,84415795448678549124482310457865508219,3723878399124258614864468776318,70456386216624325530816945786311742850,9317956058027188911068416241286539404453251273538647954822,32470161148251430589832,2228553225847625515833628431754,30992789678531565876407676504610187,2047375332365407684828060050179816663684495,84415795448678549124518348053125010832,454574999821002989960435091,379620269776376397172643220,1257893374844260006642536715669,30992789678531565930450872033056150,10304662526724178028491843487176087,85080896402689045516077917554661627293,116241962398,299849025120578736619820447,3763492480381354750475570648480,277154422952952319776017004200585205160,114096772521,3733767409819642805337719969195,696981374021653712682104382214966485325234,2436495720376259463439580763572,19959772940113096557003625862895030,23909826915584906827192,297423793991242611088889273,37487134778853996598715,295011108088938300936132028,2545476756236518946122540258750,33649779844097590302144,35420667275173707650498,36601258895891119216068,2476109802223759500190170060232,2505820363166608626787749041609,2545476756826886822871376991691,383168100815253521239532163320635263188547134939370958,34684040540910610683344,272041074722333990310548945,3773371812585659403318149387730,4540129834176255444,23909772878986988361173,32321614270791040505303,3783299521305050712447506159064,37191986873674107360731,85080896432399606458278514808098428381,1399390646182648963881408310904562674505182,83086648750900355681845256565642008032,37191554706249824998882,3763492480676610709047746139619,37486702611429177890277,470287197922664710911759847,459410703171527897864082921,162183666145628865762756640558666683883,2505892906980809658449489991148,5397357526731454605132858332396091387089720813,20852545630620338130295177129367022,212686865117708156677037263273415972335,295012731564574974148908529,3723878398533872701722326570482,25962752021863695313052498836493811,25962752089563983969364899496498676,680637185043761743939122031412482794526197,30506011840789780536690616122512889,2134500910577125790302015225219824746698239]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1049102437792190706758355654509289604762634445612438755828082402488635174645145672025052745461660668321153037071540428310756594568523017362687217864391224258517245164377578487685457401838533769851829104967067827057377786556145256004035029385320333469028143666288248661820924101087987917218847959038430237471669233192506214215327790094778374420567578885773558603377706733567998716760736738226184212269352948366416133053653562353267389564250114771563303077686027520264939201490081594767894422612521431534351683355762815624396271281302155180291155809285616199342764319917529055004267981810254155121862361008022995653677340356006792630204391664202164431192562124526730839667512311039140290282823790427782677705667742863247866389315280528963363431249097991646967270956844739773043790959190651184519043511774026643605266548230943317225043930924938179437901500668138765433713902181623821719116197924555097107656492500795812617909988799466511768436245382456997687525294100142771224086871421595404020332884055501074431412420811377572334527722635458122121563725739252900788311633334792261132232894955748961219391146107784318549838618506127775921043472307248261044970783093360677938484115981188331569866937804829781139353708913455906441219835799185199646998125700521515499337603331350751238425665419546636408781563656040001194755801752657676264156163347478260323746185986394120210197238763651228219756283700081908145014271958775931041454945039553974362690451558799463566835492204286554470858930151409510331971229678497340971566737052301824203149483960516922505405677979227939518161609189403680896060820941059614022690712983126666373809170539956252488805244507410451063698245923235126933199936028297255055123728781263006585456129820312871665302389576971693577341027014848676675345793407032691968498828903550211175061884981744735113958550368081850257585888600165701770815524544725901542762027794369493858499754604417941940166423830018840545398606969612587757323591192385239000823666012386997398097266327647815849234698325351273367044089494051782993079464216574806975955939678008459488938731953231191945966466226179962065937873322982875474020614367833411192689578693153991785583265606445069942891518435402205007006155237363317499483590007678392756177032795209404994016541044638340029727699421394117499028755890464848651598347219915593698063082982760458106058727846434405886333757191643810770021891231318047682639304947815469469714940002705194169317768591327748731461255785533053766200794736299729642321142656833485400634340039857120153234808709163509355012484164819755522426123649890678576889900357815943559289193458159063784155008466578783480161905241285091129474337237337993817916825203730565955228258131697776932153444011775527811049139349139533132240722028518561455872154053658228878766941752933876846091598011611481638918007674141320131143605297623674781019532869339722817676247020919752462145028993892975919363375794004537541578561398123046157317948382347638190517547335761811731025571985823422073867069049979974286992016999809135665493672060796139377127005119016634581273779459637932638100412368164930393408553262089640093815886752300411116219999823950374098247483247412958339883040986786973531505676)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1125473186451626877995780006771354576774523099680019972,24015412928616427339378711030011397,4130035162553881429715332240904,85080734133502650030519274997690799627,25962752094399687247816819125556749,769331914522689919143400793542774649329502753079465486,6302382007719675841889321057911127360302342767736928900624,6302382013201020692849483144435378907033331800447630218769,6302340103544105793142736678150929282501452770004381767186,6302382013201020671068085183971909859385918804232810829331,6302382012835422254283374148189573294024121565703767889428,6302340108660476702634903412138049652757381990805895681557,769331915280915244595004016183204150917187031899870742,769324972166845244374217045283107590645407768751937047,6302343099623354465645840102036315914416563601637320726040,6302367044866180495159251951208615137997557644436104844825,769324972166861586567811222931307006501310385448326682,6302367047423986766449920303050195880996837772570546968091,32174472690159508330012,34535655966782998517277,33945143970446965806622,34535439789602838222367,29517817253581004346912,30108185121534821668385,308303831273912288226481700,302259202175839138057459237,360275538129065881879254566,360275537912893099765470759,340930363831955191593768488,340930363327552033328272937,360275538129070279925765674,442483380261475680100226603,319167042135229309839873580,442485446314837330271344173,355439244482743809409619502,423138205676134613663028783,308303831273901293110203952,272040779628476411782600241,308303831273901288814712370,253902021312832249476519475,305885389230775280165754420,406215605402765844656952885,324003336069812545592399414,379621450313938522672109112,257528946796054668970464825,297422908529495076428682811,297423793973223807016080957,1257898213499540007081870235198,1257898213499503969488221247039,1267801729533547841065361479232,3763491271455481050856539723329,1257893369531489613829794567746,3783298311641415378067088447043,30911660032861337989466484223645252,35049271596843900279592537636476485,493256788495342665231177286,493257378863210619048629831,4090301396164705704361229620811,4248709354123799555275068380749,113023030862,4288306508353313674623413556816,104430671441,104430278226,105503954515,105504413269,105504937558,105506575959,105507100248,475112864947218479671547482,475123491568991181428037212,106577565277,106580186719,484794307758040261008234081,108725835362,108727866979,489619974782594029768021605,489630601404366731524511335,109799380584,109799904873,769326433668504356007074180599434004201095929443685994,769326433668504356007074180599433708945104359033968235,769326433668504356007074180599433708692902779901220460,769326433668504356007074180606687854266688883844748909,769326433668504356007074180599433708314497050665653870,769326433668504356007074180599433708837017967977076335,769326433668504356007074180599433708873046764996040304,769326433668504356007074210323293426213888627297261169,769326433668504356007074180599433708314497050665522802,769326433668504356007074180599433708728931576920184435,6302322144612387684409951687480469300581300125460172052084,6302322144612387684409952174357334991364220722187475392117,6302322145708826199078116606146783279878787441911492023926,6302382011008143728858000606383058587905949306359762949752,6302322144612387684409951687470560943235573051437192058489,6302322144612387684411946746517758096633711694882163431034,6302322144612387684409952661135165479004310896923116869243,769328626322411886866397689249454949540888357729769084,6302364052076024206722941719503834170220095687869617968765,6302376024697437221479647644089983782010664766863047956094,6302322144612387684409952012098058162150857330608928233087,30255578934535570724480,34682797512225863112321,4863988756925355652,93911516530312278086485749964461673658354257663623,93911516530308289591192102713430418205260385654410,93911516530312278086475841607115946584331278128781,299849023030893115283379854,32470161148247404025488,37339633152164432025234,51629015375420936121376433314947013090819497231390794979776150,2505892906980683546669371758231,4169536812676645655879899420312,276876482852898319552911001,295012731564541987458782874,287752387290192793398777499,290167876593017188353742492,295012731564574964215748253,6302295190866478547638810888294636752226470580302483068577,769324972166845244374217045295197439479637990884808358,2228560484568226127152182892199,295012731618624756815861416,2505892906980809614469024880297,6302295201462766831701430596487899432348430185101643781803,302264220284781501363099308,3819512132756706990,19554600181095744058267587171194543,2416735833167861145145346496176,2416739461273719756116578145973,4576066273292424887,6302322144611763170987589027547147759041942390975021487800,26043881732822558899625518589286073,20447046011897116604632826269275835,308312981777792936201655996,3169321156518168458377012188861,30831778316589461103425851427264192,3464738239995405483866883402811458999402053232645180098397711565854401,51628524940925243980814177715264631443707312650280540407371458,422943688751909125960471639684930738195200362685676810521516742342,6302343101084856102979401476231570578878888422594437224136,37192960029468036306634,27451007124446385706699,2416739461273719753907621893838,478748793378407555699513039,1881891329073773311748234581713,2545499734240176183113789085395,35569592490168375711445,422942081642192437664264495823530304930234052196114213963805529815,80271873752,2476164203885642158507327035097,6302295190866389344658016765802070609353379986855922276061,2476109802223759500195002423006,2337456890013122228009368131297,2436525944407211570107343935202,264782796933714012697237220,2060145019929785945975989376741,295012731564508993519982310,3464764572488383200681459741378416732681702676373455309885440636786408,2179001772729533281170834888425,696981374102783355927101626065837685741290,28383027822257702210717344198245595030497669146181283924077458551437825772,2228558066273847025726294824685,277154422952952319775224271699651991281,422941679686987038293220813735765014901373069619469735074316195573,83315049540807017343475764127626766108254620751610,10170294133399294109311005329875657360950990617,2387033735443474937917381449500,75729799970727545523862041316817633639645209935001110085572397,10304612958346393861710747389564720,696978715322273223973710376501422668945202,443691420259010822885676851,10170294133399294109311005329425288599973435189,1743228743095269751715900167990,6302382011008143745197535744569136955575997594855898650425,277153449228916991009379161167478527803,16770857370669050256152377948602193532389824318,1248192556024252897748193200871352530198125431272707916,2416730997464582686614689027922,3842681951956134581177951197012,1248192556024252897750059400435963356154521565572306780,2476148492572930182322506864477,3763492480381300674281539540832,24989077562165678022353925388539745,10385831797359241744817104956594019,2387020430027524740010880669540,279289906678997778231400294,51628402203580384514713135151286969803909125383366991368460137,6302295192328381663728801136964871102170636382259064903532,769323143416350856503280947002544259045969766588389231,37192005138780329482097,163513705180270131314024230653755332466,2971262829455368706821523380083,17769470778161000238398614088030069,2079965362136568718453262358390,36306615475246240864121,33649959783549092665211,3060328028448395935792596391805,3723985993964926174641591162750,2337458098201018016701543389055,3109858921414632362678089488256,304674986644565520563869569,37191734672094974875523,2047343430893508856518516177117276456228740,2292346735076584550212145894468149568477061,26043881727984345999176293940336521,19148892559436573398894741836928906,317309547632615659758158690172641915485339541842368399,2268127411667122595333709862800,593522905270037535316515603550956085778321,2831228796961461296053546732536721234015194157999775204918080143399865074155984792,357857391305911442713319322,2832520458062155433599218325404,26043881727981984815934859117729698,4282227697371994104678583400641466611057956776,97988745129,22392978635996709780170508754622381,2228552013379490587304383485870,9612937585880030404177053209725538007038655396531092527030,117291216067217618419757989511375169434893341104075,2052667653387236356515124800078343146805201,51628623008665409903279656249139235102402394730703314264299474,51629064415277878008335746474532555291502473379433178820024276,618735427528740226835340080152481718873680600147093658484227577817,287759176754973586400647130,287759176754980183470413787,2069121502376488532258625379062502541662174,769324972166861577927829250329353832626564493626087391,295011108088942715088803808,2228552016921805903403476981730,291384330431876630674151395,422942483155919371300393267425383621729224677844943323603070654436,37045314008291889780710,156867727846910454503139608633998448615,2238421686427551918456736684008,295012731672674566862411753,263883642161099218228120454721857394667,2047343430893508838378135556919698744547308,2069121502376488532262019579972065099388909,114321883712410851132480703173998286831,2179005401573027461312218011633,2228552016921805888008971622387,422943688482156980212513756685584716201288401680330899035539150836,2436495720228595412470688684021,20365995605281247586097345128962042,631633201055779883844005971854961755232252,275662537807290264305571837,307094757591989314265683967]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 123982140951624294685328578639226543955778327692196308311140591190676737995333518630698652628618424844062875065346211070449428702915049159678031603657897202053899431517821577290714237674567310480935401719231656379711695681881955491723827168410571306390669752076025835102055890624197368505054343922696317396343668464777610376274057454148304824361520491141335958956280144361960112237182037731952317025494768276335842856520295575479265215993175848688338706009010859929116049588655309727426549127130897025132260131889419670868432219137049385268121777589389768618068017243281126132027771938949789764552648504197440383961786178749201801040793495822413098019324045888129917044419040255954433996629714045465560117163326187825740978115097375525485359435918040881880927324534084795664187151461292077343411294339203187188020484547179058985901776130054090726146185708266812691160028545298481864079462819617481112358800717030139881456132843609271152546658533231246214345285236401772051010085138370153899072923353437324041207827218631944035218371660792685808711801148630500343057156760785617139947943545638099274575189380503400231618182260661198708843107336956223384562704706768617767440274662108597980266238849783452210475666114888644099061701905095844624280942570101887530257099230091315517735594904047640407041776998073594961546251663899216743349325739853927190184312615887003403972995551377388988143719216243005468732941016930450591424538959585961622751725297107100162055799804904813308507194553459172680091844571230218067545873180712515933010303905886878029054765852522001787409462591221978700989414217371510345795187872718102917001817474410476187871419810728151952749298095350124440852414063029908268880384162212861124204817807514600175047588512922306657853713957696912125837758628771242574796958813972473856668613864944371052292174734998839160085343211716227751052327987276054184729564010167962131924033082397242721889766903689656060233039049522444866428112271868075710277433919456058563269319745587317051834069161250697643151167705843337159539762006342662547279509008308539001448676205337318337059594531754152251276716934887991341325264075292103560723168369484307148144045211584747121391550823545879085965935237190267675579194488035798254282632928029538559478430938540356454927279347099424816490947272585954081935851478024148147919540325416483083185152180987153049579247666123918993855887565162223551480116944261493652845731571441877357868352739588749003857162991171053571399775510733871464042348745489119354712820902746185649088662701651365073456459207902492022718569861147743076197599388586267700997410337814059283656582881241629640342312722430243624674146176484570522478240139531636665298509877394711588690004236613731888788501565702925772382319010953646806909454952010058539901239424569524356721154528160494472071602771118980728212135606521467332985029440892441793397830139641417551107960628987386678309773418322599667848410853032211095372009548171858859943749397950594860759776665513109317651287420392234323584896139851871293419008213882027281892843467447921980980504569845234828042985801486539269560726001366904565935152119358963526645719319313104631574808217966021366701031072970300637192742676463381913593857324146158262266204766598921365816406131585682468764327293102264973006216596570371776476211183092368230210473001952044463621421216874145771679651918195263536378690364721128897668236226019726046912421930799428658537239146982857105127298437534867232659689125578670528249148671419467969150380950034244877165299892016315778055883412682861253937385188799608216651173684498167255913549350768767640208404894827554285492309094358946459748276446367630747277662073285020078702953523006447229797762361312948089839385265605317721871702887869697009874769122830759956459354401126363500947437381062626796)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [259945322155253498645157888,29694556988227655855195027222861825,604413935096909969432821738572785043838987,302259054529806964110563340,51628941800665908967493408669576840402104150792804145424537614,1361255759516408360197053730528824851634193,422939871709999854038804628538769590117787374471949465134396905490,51628402215554102053955891363952812210372467351597603192346645,27452052210267646138391,2436525944407193544710496753688,24096770406033785638477357816879133,696978714185903634628921937929201616295968,696978714186309683797953633063040772675617,93912497991788045185763440312044049601432825141283,27451889966313866500133,34831632655242214119463,275662537915365662125955113,25962752096817538851017280992876588,277154422952952319775224271699652515886,230931840426270136929818672,28189921929233952086066,297428959638095568348846133,691536856150918650112532729344155108448332,29518339723916216670285,302259054529800367040796756,24339961177119318538449313496078429,286547741313379242513242207,28383378327897269807678817872812690879484427032183653301603614301569194081,555397985947615214664174516283795818289250,85080409585228759254296400410623383655,2476109802076023400422259464298,35569376273393716303985,13955308070362652726132898336479346,3109856503562993133419739551859,308303683537808117436684404,10225193418219527299371861103900852836386578946086748231816,2228552017806835285577062619273,308303683537812519241291914,28042438110221288937612,27156489916752268073102,4120019202840044132796371835023,2337443590648406740186889230480,227305653569578170133059729,227305653569584767202826386,272040040677724198036314259,51628794684087141195607258888348073379328809374679305635010709,51628623008665044527870323523409684181194215659948400281163927,769327529973176436702198983628563346456106439682594968,290167581445112009000786073,168822178809387606603971444087015479451,1862070986719092325309359888541,2476152119645536931389383809182,33208084954392925542562,3464741532812840359544782547155128138743586373422406576776867109705894,85080734113695610434880810926968805545,264782796933714014039349419,51628524928937640793169105191485185995564351756629843268376750,19959772940112653781115855713048751,2416720116099134423836301367472,85080734133484510092530887390011889843,85080734113695610434880810926969329846,259947093583189105867266232,2436561009897618968197820127418,276876482852898333780482235,24015403004543931401038843736168636,461828554846816746537982142,3050356800613450082211859142847,123626479682905264308842688850356738241,3060338901991577922423774582978,3050424501049752422387882268867,290175846667452899757824197,24016026984352613386135953000929478,2270449032992933821782380903406934020233423,461842574372319363671726288,301058541308287839143499986,691536856231969060364920366684918390986964,307098446706524521676904662,305895130084535885419649241,6302295190866746156581193255772335180845742360642165446874,2228556853214911784722152954075,273244834714925284021344476,3050424501049698372593137064158,4050661917871631396599383660768,3050424501049698372587767830753,18243686561005654557808087485114705637470836966,388084079850297963568535783,3773395991840137655824617052392,24989077562165678022353925388409065,37634727000958949562603,3423140386208717037,24989127097901136785827552086333678,37193104124854432078065,3763488853161210035830299433203,93911739766462593582540799882542461917154004736244,6302367047789362175782646032601117089176304870640017774838,455773889440793453876877559,17525824341162468728607610947967226,222466703393909317098969340,304676020545159103629891838,6302382013201020692846156666852549190230375812041643694335,74445774203715787254945616538280204544,6302376030908819103901436418201256720339273175672298969346,27599482034482358163715,5709671416650001251754816520731342320740636933,4327282089772413536474130110647077138121460557721512021107897733945609,3138925056328095858046691413474105436803434633061927688462,32617663014660034664719,276870726549892051369924881,3763492480676610709049088317714,769332645050386777795848291872372037445426777228089620,422939871366672963861364212047461963047222319596218894970971789589,422939870974351110782618738613071064840028498673219326529672354070,422939870974351110782618738611741593455328338980270432102376577303,3723877189608053051911195859225,51629088935206531862557480207679242469173234824082054152395035,3464741531004176862250533589436968017520498283416040666012950082132254,299849025120578736619821344,2357317124706043034587751717153,85080895838114635599865756829499791651,374183153098463745821511475211967241250153042697918759,3464754698255639559868549672297949556608378795466982779564666937186600,19797493857452180447155474391046444,85080896432393560500852723380489984301,3109856504005751019983640271150,631635859755516942799583184777927449516338,3050435381382074904257051629884,6302295192328381614720828653927085725284613383482693163474,3050464403865959064571037161939,37931099981983230990804,291376655703572692219435479,37930991895592174098904,4247097968003724441334084694895138571678206827531711666118253646700041484097078616156823404955192212614900672919500954111]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16754180436728888652698625248052823431294222662118991967297308813989555724676867995310859023387580727750141089027678377487156983890620205652048517496758583939841922886767499411617375913443492788826604748292151705484111893491006510714433858383055069118813418844510340312373773821478438063433988800887129258245034676670397326188913370160322248090626025166622851119088227664796532583046363115281090187592977019945574750302905245304277746606016845842878599693473218795458755789016268675612502851412263920842202748034344358018859255405481185115223176556487223636679423224740777011027924778193595968793096459507786647760094078090157381046539583104628472631398358462177263139846393498210368082194503908819341883098029832793316342051269130263788083240242983185955495136071185343689145986615210579286745653473862669836558340569483722912749736193366292537533922977738911998240207990948347455215310973016914177129182710441913574332655628640183877164926304050637803589767709249040520777370759876399674683977915217352009930486222725568700241056888966586035108346558280022665127892496646470076343366692276056934759242596926329538306579766957108768715244597852174698865758511222190139166991009439972471157512055718671200578213338603456620442927528188315405278131619791717255860798116480545273380025085291465179488845184918656182973338981891669109905864294591959640033558307911310144622312071438164101557997632179403930783989270450588135237986890285660536157494486887948410833253835107101826609607739566156870767084311435496378096240280878220062592698896364673994447921750826436678050201465178031564147937121203359889438681881990321075999795587513767053094349060026895295182579403109499162869855426210491920879943062805800688515229885845434466976220661758724143965930162141296736194239964570066657159832526719832491464960990238400248552313741086470530821450412329654101919116205953640918710212193364730965332723476196524233707193855485984010948631249964688249670985799369119731503882986070735552232931684918915220161644862088577065330696024429447555539428094878320565548348729157483555581944456204643995386156855038637614881267620824566799865563397047359220656746497312636711388628821857659504269477165863106990471927766020966796636805497840764403333838429596859831746843638300034259099267329057127518537962846809625220948176362181537235249011162946091890747112797288624188919449726277468262379191822288143104551594871449085309322223673323846474248428766613916317936913176065760740248567964099831201381175095468128958064695550472874216751826619870862140060995400794249462690039513824154554953267790317945669984487309127769651319060705299401899468125733338951855695293068900233236349587699585786236371452253710016606213535217803228982756345273060903350076384068952654703419072058527848459314469023242388428984712897177409959726341814352968952657957447434834176249117174815227521644678850400232681176343242675543161722841666761203140516079144160661196462973796009399785030099790449899251731494680107866751001780072942724453450082417844521293734100087595452131838912736719587324821901821002279384373918808074723351364947309699401213339985284068222406314919766888293573856794857083037728505553993076327846006915254781696002420602586202033511304293977848302598729405870132356549019602636149927229563448562858293075489883652019475764090444022316663458)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [93911516530310284244482166652486251561118218885699,305895129976429699126925892,51628966287653044659946509807743711296684175819199268902967878,6302295190866210906025998064158106712523121873794687605320,217632326569434120623266377,44214974365898902536844484252674918008472383724107,2387032521352242679496432884301,2416735833167915194939288623694,44214974365894249751705042562472903095274088569425,1747775317402065271117677949745274446715481,5709682287072412713669700215611147825574091354,4120019202840080170391631829595,3050406367162404153156858976860,24015403015424706445376282373134941,3050387024349290319090063153759,36306507388855183972961,25962742118343085810029934066702947,297428369414349415783275109,2436557382677474330519436204646,422941679686981059290780718350670526807212015536208034340378286696,297423794045288006176938601,2466271568626570575564973415018,8600751901146032489903186796157549,2228552017807249618943145876078,2466271569364566459110237280880,25680714304861597833842,362686601186334227162307188,2387033729982914386746694343288,275661652363574724636482169,285334093019179959473773178,305893063778893483495561852,2228552016921805903403476589182,85080490189924980418096507144166087295,2337443590648406740186889230976,51628524928937274748688413854833783747952719631333565463304834,295005647204103770776640131,204721720121241474753841733295697861252,204721720121297086818364402644284643973,51628402308341918004820254505315751385099605690167889346468487,478751154849914555341413000,74445774203715786664649797383481399945,7871280268180496024175118670146138375515862691435361016485,383170293290662524400346080925110632539191517112375997,36749301299813494135487,284125314881608709078588096,3464723429449661008470276176193066140226442311301703107292857116170946,2337449635720280714297320446659,257528356446190115056556740,33797732162838648167113,291385954159734693022898890,357850307612056555664677580,10385831803406085208803622436248269,3723878398533872664338930375375,51629113455135185716779213941637424101396349215113885714258641,51628402215554102500030692342789822476214754249005837409622739,2327604145616478826740408556253,264782501767774641478081247,2268154009510857614275298368225,25962752021863400147132925269547775,51629113407235198430608037923451366639004518655862132985600893,310731423910997518628428670,297422908529501671079779200,305889374159862760184126346,291385954213784485354707852,422945697032070748832053562359220189949348210394228315151482002367,310731423983055112666356672,247858867972308196580268994,383169562539881979214369774700025911154196340841585607,422945697032070748832321225746781264777200793153437284572467600348,4716002116358757489254553320046568380333508817713207777283336163256075741387026729357764052351117452341713919]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2214210262915058142777280783208014727247750484004065972895508614398621600751548912395119612270259169918189971950561318093917915306069909627706326229487612289751893748150473283500702166123589421558911107342159572584001403908856917199046886239755734121559737232090783611365874520492468693219456579210376508874477645153813612814680769685581517732103222399276578950594349039699906904726913916859318893280823463834624031101315912360357643415100741145016749563262388041742545917957946284078297871861296902844576628790914295296600825702357136163672654445327137932349658552604577724956706499637439508657943241275746408228266857001458533978593871184307332959019484952182879999583424578732566226292704181395560076983810831403896914058986950500939426984614274380980282679582830048748447948905357089525511477900272536084117117658866140684090760642629910711964783049016511833884007615468627540064216328738754279952582058890072579045389973470067007135956777510190004309246614078525772231065126021321350186442779987198484370202637836518713043544096518943399297238359193392105644139793186794661861707530964143263771314031586989594022239894309149331559781852293167798530940135785033329098080298566070358215900876571050492445310883851684031676862382880355013619216374699035829266099647276128435152061093871046391786684719981552588830181731517192486758870875093900481141660514143179199023808294636446486648162679485820884051980338540551040916284528456654488002604458723293788394623232311659813375785833057230769000605230074796971825667410543135613287044110383566520327037146119353285699333143440251245811181946954372666423521561666053933094948661061399875743129506726543894313918923094441771669692953936073474716470184144053829193497063076783919249438942758602493769023984603127907765737405701799448864229419587526509276009421359448767249598066879858640481662450457943690743866678044631026836063572666122665927753365368600306096214089817632114521864234212732047328924026695943340869728181947399033966735891024799790303802603900138652110005161467088297499459859499697544190838958040574796092835399714281713773572430948534561809342532950362294961706853276888698802994342417519885893142697497390465657814125139980055365686233048715938715729493832516979444856928657025640320917830275409131041515862236170456828831788006644939849978284802758456732742693023538674413795068994343945146343784838230704294003409811166324726895931719323139475339880330755652421316586721963638099535116821387745804645368448120116960918442202678037235488326761215086431104582452252312968362716787248227134851142509890433043927447948530772746758612840714854923831724035189262869759621361378013565997905500640917699980677189190171894466837924717161491530991116666886353533706827829880202965051907441697386826092963837358821914622473669863986747870762041142233884930552221130053835779737576066364316939387993738754043014228690153903259961498124160164157949572715615902666545289012165178284951176070071994400494931498515902355464582683567302194649129686363465729380)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [696978712887878944851374525505055321365549,34387757689040325975118,24501794604991983818438259325312080,3179184781248305345582339824722,3723878398533602450560311926135,149555675508627120747522684244203806104,19554471362787401401801764527087012,307104349142302925967629733,6302382007719140482426487432857142517607290617182270299580,33832327020619486815331351280917951,24988770503469386293974805406064065,3464762926381027932495881800472089486789882892838605837781007322095042,228514579479236175826656707,28383337896205996900209866262086258075651403722857355666570192538872094150,275662981718212695444561351,6302340108660476675384399296936406036264735230706157133257,93911918172426840283547225859751953689615499828683,28189921856644709293516,17039674998013049738214102396634022754804243917,276871759855834540557344206,3723878398533872664346716020176,2179001770811017847711100739025,33797822254624552361427,276871759909884328860098004,295005647150023189973278166,299847400960540079474613720,299849023337181873363262938,924931777783629687219590047155542843048823326352023021,25475914764209097524518883861437935,247857539806734889492553201,2386996253282290156061313080819,3882326258719940343936451812853,227305210955813388692921847,1862054061462415769924861599225,37192960029470452227579,3050406367162404153155515981308,2297888753102746234897924627965,308303831273912289031691775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 23254712794929594965722676698129052536104259009802435067205946902935859964885412592636524785020073962226029435896234906601186263809425516468048033545597099365634486011279068741880317723567799329648248886985131633116368601324557488469806500144002889637602422347165792939584285447182080073644194146188879515780593771621386175693046591870268302234550460970320823849034344166324488534946028133196159531009901667015626469544696960355996119247510150690005767356541309787093457536145047800995741934861537509808739209646091815245278416646715418434643589825762556521389489600243021747765519499681459343792170758690863620745526197094809588157162182818339368155890126045498596564707706348338386330840861846031617542750023768018317628471912274427354047586886630259648938261808843807949091397571934942564784384792840225207744086926792292368794361003805720254099542823129831175015475913533258265075047158598276846712638242781040257345793075434005631871635311013027492091524593596595574805743403814841901879700355284100489454189374273531414589086599532186097233706023492856058903356553159575508316427153541097736618413096813645508754142318796019089647875133705766329288746194199095858501351235429252186658116467171415484432076943256312151831247594745043087708894763995641503649059399742991272208864561760992439479697053251693734286761249954433524904601928686593642650978633759407201736909500146337236436235129840149905350373906440311953671862516652241537481631637434670612118941864583502596355260414708428740338871494873142649688929007374852557597486336885713427622403559266506978971321730728717714153733793419335628156645040700934073741131339527750526457154414730911064923784959759079886236473021784382533967493483577569506585471535623119925173508139067769896924235074239535501116781135253928308724462373473714542805469351471182959868497956941661964734914446631368473438436930010337533601634273829418243701877419375412192809011825663288280426262886358072517536360944545025628927564259855774914728772904959901268025742288801562273643609874107375876354692489426269908374344334370573020042105392715077270309789749570267346522971361718039708052671283996767538817053182404518966317373025042287765901233108067634290812866460258004413868118373742281192201228474055131135582092662346378167375187776525428738376116026407012478244451048072786394106270048387311621365462065904684368825645978040208224865019381816176241665203059230819273508774310813661695732688145423059449631072079530638474238685149373647111320418509877375631407263213211960297989842099253192224382296451937724674880950013015987631089121812601609527997931786312351265174992640560363793698697080055898694767525920154839793917964260145545449411697365197316654482035851240379524649565973618995673984843274019376288906555923138270743964701153917283710211457303272837412352606249793676522340238037108349767213971284779040173301542695570831218504752126089084924760590506629666072234104713198904033304)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [769328626545419315587536567807088695889539763644177920,33945143977044304174593,37488323869908681137666,37488324131594596032005,307103759657210868664344073,3297028587833335307,3549205980934086156,769323143594773151645138137181076247208313383510384141,93911516530315601156465303895026760121194485423630,769332645050386777795848291872372037139182002566897167,6302343101084677658882925834878710211391703290733674143250,769323143416356293709910927370437240735810918737550869,37340443892473248226838,35126834603619243171351,37340461887071689809432,6302343100354105284293346983264399907465138856397160881691,33208084958790971989534,27894846077230726389279,6302295190866210906025997901829499196480679113676452830752,27156868263103848160801,37634745028553745964578,51628917295706320526083536792492270529287519245586426445995555,442483380261466868974722596,459410703171512495842434597,291384330359841057743478310,276876482798848542256012839,6302361059651600215758471926649447460252154783412163747368,276871021877967608932834857,372357417537512892522470954,459410555597559907776634411,459410703171527889005485614,301055737187024657055358511,302264662988605082016063024,243019918301084286475345462,454574999820965605759786551,1267801733813949090692437679672,2436495720228649453464509324857,1267801730861713414372449492538,2169124850849731419436969729595,3050430545678850488933465333308,6302295204020573184667178655826888948016180673144012709437,51628402215554102500030691013318398158347026709098725817753150,422943688359446579598081068956529453464187075070591067788821175871,1049896472307865294177635114560,4129922732009214690340228734529,290167581445112009000787522,422944692965566191376523757253711744776323005444213712345716006467,2990941722028486155076035452484,1267792054142494204109090364999,3050387024349236258299932614216,10304702129925102784113584255573577,10304672454429650234265696719576650,10304702164990592434862950156377675,8600633083084024112648552952438348,3464749761139390346588434667279768082151031480080138206517452332113485,10385792185696870026159227760057934,33832327020622881016240913838644815,10385831803403870788840456084299344,20608176124192823071773857920720465,10385831800987052239343518724267602,10385831800987052239343518724791891,15091123008167146522075523541245524,9087618921352024811390322480586325,422939871758991822323031732563279976937923024176117330094721375830,10385792185695836269885367168310872,84415876746671973370733302711711669849,249923746626636680276808676727407648346,84416120135610186781315010644698668635,84416120006802767036113277992681086556,277154422972770233947747054236986678877,422942081642192426336690093532956401440131641175262459420537560670,213351479175056795790732156204454551135,1241490983080968519200789682732888321465952,696981374102783355927101626057038639701601,14317775398827192630992840816747663542198672994,152367255374054305724008349510814931680996633026148,1137445807864647083870656279453923267145172274601893477,1248192555934793988723529972610682611881254232887860838,2476109802076023411418449387111,276871612173769171545464424,3723878398533908723924691361385,5709671416650406791040807536877792238129651307,226095842306254599969644140,3464754697251131630728731183583984794116922459734782706737840072728176,2268132247813176961412035649137,2436534410725430145565474987636,152367255374054307590207914121640978149123480034933,1677068371670753600593998911891938563759740,2228535088418015971499210841726,2387032521352242677289356566143,3464771153100296464553512927883325255668579658717632025605155149094529,2505892904176598281485359750787,2505862675570295097027421445767,51628402215554102366215330785906411449023174653081048757608073,308312981777799533271424713,10385851610443466499399507460267725,5709682305020803908233921114056720738251120337,769323143728577620177865904272338242528715238670638802,696982703574187846202461666431055875579605,279289906552890390252822230,307104351141907755173977818,51628623008654448462512035815458231246517349439532056878292703,307103760846097396468326112,461847149182795861154799330,696982703574088819461061451322748981092067,272040189134397693611646692,6302367044500626543731388012103233233479090328910433656552,6302307179566684499518778531931543563560209263650030264041,93911516530312942700493545942712444632880609795818,307094610036051128199585516,253902993706008952314042989545632243438,422940876217964916106171048781071512503702773924228471615648997104,2047298245255517245697725011624088254586609,769333376960958539744623196570154359315108490007322355,93911516530312942700493545942712444632880609795829,139587679539010991618061380283449617961382667722486,430393531643407235837730552,25962752021863695295038106232692473,379621450422038109479051005,80390975988276670066457851955124010836098901417733,290167877169581299045277446,2505892903733876423708277284615,422942081642192437664264495823530548368671733290852970843484757769,296213834703536110908841739,51628623008664679197062477871022323259263217113435761464876813,28383270488110199274440163933323797961169834205272018236993161282912034576,769333741801149973747750280704003202880108559408078611,422943688482156980578023046712751819781274637898896258180658274070,1822466577016127052733388955415,769326068293089564805362984441454035954234963583606552,2079954478262417324638456094489,253901135869125508853243675,2198807604727427660518250979101,85080896392779479686604555134277328672,769333376202733214293020003653584575104294870507101986,285340734711847580704874275,299849025319003227543576356,2030464684493664487332731297574,26566410217580742483752,2436525943521749829174854393641,276871169560024181851692842,305885389230764286928854829,295005647258153567937765166,85080409416844729344488270072202436401,17201464286141474253042658635292466,302259054493771569484635955,631635859755516942799583328910709858901812,383169560621908991149091840032848311675872798493056822,25962752096817538851017276697386807,3050424501787622185336264335161,51628623008659563941353607752312924144629859569131645968883517,6302295190866344743167619704575603043535255662289938063166,6302295190866344743167619704575603043092533804520908824383,275666374730057602871631680,32322569069099636367169,36601582976923270946627,2387033729982662174168150744906,28383351367950200652799761240806570072798196532954142714702738634585710415,25680461966938727554897,6302379018948916534372989615851681169225059391510945242987,3179155757435102593695609921396,6302379014562716743960474505205748081797076916215815118783,6302379018948916534372989615851681168929695313549478633418,31560687213686367657490837326208971,2169066817982630898791155376082,51628402203578192262257139461848250061925723954195141030617044,422945496164743377441010933665617414704817803374694034871124533209,2258198499187486286597552512986,232516745514814934602076885677091234036274329682380497806550049124294348546015,127827493566777089710762702051410279917083781551288057404469611456381806211785465355608060,394966896690048677122723233721888546289370632082272956956732432383]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12847104582128409327785159309705949536610852252085776647303435965975600820223954303164991034120377598744950267332391544432494822776510783856760149857049789706428873309560769808412852211764785823130324346753979415023577772950069460068034391497862775448176639582390842035286932067264080360661783875158437025006273020300681516098960350549476969835197051367804633569878196554386724527265931701215748495318890951876690673853548140152650937610662571277300416969798310060315045675371479384255920960261739132822219444226559700106113033504831137202514180731275454299968726940069051756918588317133030415223900815936698007331155532190260457690101345555060027025927610086520797568522185466442573327865000166792405080128605505369080989130941988148948636424905463140238225115044451826319580067276598106964935733708460311600426500984391213286734387669420687809685640903459622417098962629012860338418249508987124826263244620130323519140551038597904770463019684707585077409835596679647293661322776811406535528294533000477895780459099648116451979397279962554966560172557240565191370877358794485219141216210300963018950136308624164558267752767025112492577502054737238169111295926589332874446025727426251208137802560439866904940019518758223483624746858876668905502060667421230423861109704804726264459500631783645489184158116883677081538158366746092028465515385628749726033774219698766776681592881542775670456612503769485436490187246689874843136612343664101522497243163644462148291136106090048667035580099394746522060026221065645930138558752794032785354663161091268893705367110512601186197806887150957990811171590857706665919325889566486424484072993327987030128754613833388454979465472115402775332869776042775238330240571301504555236639059381793518625030651473446463266829492055562912909095824557074411072693002607586333481401673404024501809588795144177951075155133738975894867423846400565555360290297116588357349554791078546131647578775641080699164294247994872291499696479865826573441784323870257721117816920585870885320154879198133087638702066073746598055082630328035448862766999931640559494431045684441042925869791173438409542828862110574121105048980897980844280560428840758542193640677513354128309085158460563401661771444878455478025345391148903168476068547745923108071456409630141636401013196650290025947398243006964738922957758405594339526842212827262991072360439495390643449303874886957761149925258297381675638549043131534999604509704799458468993519170253668249936166652720685999640926009315720119730948429104283277743725269151278705874529517158289690697709169595273139270241382932615879230357017140956850793778577953606450821498606150669715016410986762361861945901010997667497112194442760323210682639462982627526185585328272475475950390489568257624743830417794418863742199511333375251885029012195503524991040221754423484938144846796403720320285916774033441866164916428295551416994605581971110527614229548615418209544372417516684095778322601923429856627853711626218763247992130384916755100391576954723952954827101578251660781254131320161707652994256346996970471013752644464698836417202858820998652743181664633539598426737379367334795918789803952268203947643901032054566349080004336797348249397446752419922048280683672057740319529505244116466079748635122579821113793156579493048101786722726808140052071489143304592446484368562382442632809586755816117042537971148995964651484139495479450479537190720088378256903347371617602629843354735925780448889233691781643466053017390610852347573841398800578794973445339424535973187296956415241481817061158)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6302295192328381614720829059595087259454684423488196091961,253902021745186611139289151,37486918810581583503476,290167876593017188353613949,769333375801140109032858623060703773605264763403935879,307100808394204299137097864,3464725075959192164394207055449901737121297503195957510214970510712969,20203696714369596246749858442813580,308312981777786339131891853,291385954105731089848115344,2416716485041508486718147174545,5709682301697571530745411503067556399972753555,6302295192328381625609864638825650719549657898571579826330,227305653569578170133160091,3050356800613450073411470663837,3050424501049698372592063324319,305885241656822690489344160,74445774203719413442108641271005520034,6302385000873467874613942557421227833523756656943349145770,276871759909884336914473131,301050276284162521898819758,35130401162714250272599271438590127,25962752021863695240961919449342128,273244834859060263306502358,2476107384224474260752939000044,296214573077765996479422702,3842681952546502449131768652015,146232605647891251157237260398805655839,6302295190866790758071590317018621881125781837505217536289,10385851610444942238925406371914067,2079960525695456534581293457775,93911516579318920854829148100791364611522766938481,3723878398533368230394339828082,85080895838114635599865763428180500852,305895130102515090966094198,3464723423825255197041088352942494444026315396540901721491609414377885,6302295194155481734170657056713435491412028179849297633753,37931063953180034703834,93911516579318920449072012462546185441778868789730,23192514667268500209988497679019809314414679720902291754935968478767701953098493043182,173988693866272965060741432450040676949743104715268316892895423594943579421507378955723150209535032454151152907616768404496949759]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15718896571713879710770527387290598150243446303575294793028138323051404085135514165353516854114601674880083697945462315532429707238904148805279441850200402594751904970090889891709853004923125428975777680241326317571215047914794233898374585868914848140322118016960727970789123929663238633090858909055946205101376433443541794666901343202494714698709169462944235352774397066495723386325449216250097357893361091699142754029589728864745582668831851682910532475789080532150291448395737886926535792735765443399406929176350025363450492351776027154563068201929199821971541634661696750742239575622663052192571411441388848745336100803876822867553447976048721297239557907204682656243390796437848606307583539516915715390107272271989726897514679186917177008088901552790286307449897191268651228166942557525180198687259171449852575448077563313260516153905299330892988149607157449741867230420667534098773190006382336912219902754847116304740107993900877391576146071955729898299062407794849246764353352261362142933461603983014664702581203459975085169907546400315728507906599233652653839568010113377648425217191486066654212438223844597921879710107014635890911496944135468300544859281251473142019514639981187420690038472383212224271513931864898579600272589964232922853612595763008172886278935254589315562656779651110656804477444544799698821595946418074633012205524132061809584029831767798452708588094097050753614411035177667730284815188897699337082677466618845717141721749248477862626648520588203556047002755298012405527650278764221958349730770766566765152232437845606889034071260043998249432707438343747516497733954630759584439217011111405416543543234454230281099299827527429727013653297936160384826937185962787167165271677581184217071173993086745229683062954308827041704062190579467807046621188625779934409949537504655645324682371545116209264221645396501110123913722236255599215281743702385867548373272700714833342504680873413428594879196431302279123133613193412453012190976333540184736470053018128911970812513377830297887659050334002899233965908890410553547578200291564296393747823024399669285414210124988565418203338800562802021505205643921535806805274492354908568134766294444999651111725766577874072121811298130622244256209411654195055467792525481334467994472222912303070056795473521637710888148040435007244306646639245392276132416893512535533029201529122927046275600318357374265598616675816900298537837789357311459948868820532709081014489735574550820780120594345457205638363034447174653808079266329421822730430281899640138725116849203233234568140851382582451764897529680639896699638775180262990595696765531189604633736793475220161610891820701368256745625089006506343007122050165329090240402987895481390330535731728410157053654498200367833404981708646801667865105597680164768394472430289848316643692627242987937365999266209788233282320287907393634262018256406394809164473043269716668317788938538031099150254551928938902609604163109955179247364941201691460672326459694903288489536259738180619239943896571389)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [279812878904908069673603906664735580741,2060180081139792081243101995595,257528946850100063522169509,691534196964384000777236258740192720134822,11463808176186391656380860896306907400412439230,422944090290227832382254849566056514658319998027616169215674065599,6302340103543347453449841594077043205327881396997904966338,51629088956154233358381560535693360323831225172949680073777860,1862070986719092325310701675205,2228539928253725423486414693063,275661653210383417452110544,2179001770811017847712174940886,28383351367950200873482114839813756634475021781280799171075954625280778967,2387020430027470696815352226531,291384329783294536016405221,305885979634683029877072614,296214868153576194103354091,303468423071263969151591149,85080896392761338715544414417597965040,17039707665120274088873382851348301961787220721,2337458099824367543776212198130,302259202175839142352954099,2228558062141019636326159917814,769323143594773147657454169638208059898946016807003041,51628402230519879355474887788765088989456743087780556138914757,17850382531872038398223483368842184,51628402203580750113162592286783753080943375036744494619075530,291385953727318742602654668,307093872184388361979372494,3050406367162404153156858848222,1306841153458658967574555208856757248893921,1881861102090981854325932237802,6302322144612387684414605202509327928379519308998160360430,265991427046904530752676848,769333376960958525786917944444391627008176467012264945,17850679645947489401656219202364404,51629088932213011133752900841803138836840113768627609753920501,51628402230519879355474887788765088989456743087769561022637046,3050406367162458202950262367224,3723878398533872686337485448186,372371142041228717694526459,28383014287976490574160595786591176264353115358400102909347935247199773692,422943688629288529141690747523213434209646425744221093538221564927]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 204032777961145449754418112679028118222007347192780159855417607639590301685507086468395066855799900287402961641296256024374809168067905114331294716976336965446995519785054309121999086156601413762375573349648721450270186433058716900125314392925894037821403876548655610568148801754624155612395500499469182317412514870604119780246217576332971489322196007299550604870945005893183138936284823081561532441134891697410700430700036539007551051459315187527566548767544804499951757158610477793147369629602740400244395666083952392565156530135231965451125186998046075906744772997385136469399485863603656888387681828089535815094203441869241011361765570887630214532942399070970489567606427616018296192766571024617947317511388497441635205806310853407038389800484653606407786941014347305238346245141955391490403526288272784582506020238074449341728185530685783558270999181757737820009509065775788446317622880965465998355035122707245047090709423860275534939396901171902045483098973907976976397943633100378067871167643105375117824109559747598260982435762903049817836771283849117804405722248393888105309736981194717103285172920060968661923485965292157940884812909032813421116937904790952694967239037789591776774043675616005070345610490868788861419634251271832076807288205327696069072453470838481291219872721360434871281183591889928191488953224229094941044697898808041210116068693421812744812077094124690586570630032768336205700318508721362596803586040953073960902701306958799059525128180354121522246644116552950061921384609239832773833656083950487471090185514850955942701235262903174059007140751031495971023368210254622096781665897052660135259897227470723549179578075686081780761341325411351972816398497188531056990215956096397434403805325332714577842170399428541376224354564621382656238486862518721450375217990463204176195959196544362638582165078221339160515087567042181302193962964455071139813695778230349033842759720965963841664441734649228671949022026700702658922847559324958107074754532931697816418114814973690050687314895148520082648115143255923057918414430619558635549460296922020685587554747494947352467594076724386161163956245673817427984853935802430037480390488097837223120944386757901244559626901870718533259415560303624504426390895183937374947355195346883605701785126266480954272202985083514480140350660705371912233014086033483318889501650890121517811477268120866930102842821410098345076608564622604942766414654717870312848637905421595754483350642915080996887140232813884878816916359332627608904509001223005804103855089828984846077299722460191129727868294160910527835447601409592006809172808187857775819646986803134115770940017821121269733585329928890032721694558155765771995880435076228518793641902027464511046436928204109295721889731822793651982550239466167913975780809750384580922106997375898088467320582191769316283873717104920198998955386493661004083221081837885123667898774144260372891472210926827114920896752746866736166479489128689095154215125300758705328075085761929235401156)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3109815400085126236027799544832,2466271568626570575566047323137,2198811232685460106325825201155,19148912316906225125729595191337990,37339579100177643250695,307088411101245885639861257,2198841456864400490145201464330,10385851610444499426982449850393611,26043881727983903277318524911264781,3723878398533530359980925166606,3525783811222792113366019253263,51628623017646704222847931238528113242979515636061168871973906,28042221911050895467540,299847992103104139844887573,6302373031176708553003923047965219862455410705882265461784,2436495720228649482054496199705,284124281611710407660217371,2456268905473147156973986554908,11062498205793928542308087802610191740148425757,28383014287976490574160595786591154500241122799834490500634002414389830686,25317308753662293826560376598630829970616600726463422143207319891240366424645574009887,78947133719417052544643931378870168165954572469896687562925088,81357540785805537957956874517381912069737876960570876815877154,81960142552402659311285110302009848095256893603877208041235491,79549735486014173897972167163498104191473589113203018788283428,81357540785805537957956874517381912119311067481208660727997477,78143664697287557406872950332699586914266661493643075057394726,78947133719417052544643931378870168215527762990534471475045415,82161009807935033095727855563552493370998978457462273233527848,79750602741546547682414912425040749467215673966788083980575785,102809362304504366872849506042160838347345843490025257109175527699027214113032344361298623098117039146,127825732570982386796196812874353997214985818812578588841629562729520562530379263958524971,290413231804744997826248271437887448816866418512823317206016238801333245912108,207399393310001511027182605095983759113300131047838196183788564984406092348689902215570477,28383014287976490574160595786591176280971061771080065159548660964888028206,673062992346603791120202592776622026051779379861710711143174186031,370025925411832313412978838553550734620981685361894458161541611048834034770993,15603727120481248388207618759297112994666330087955071236344727882773819366209543611442,1904751845761871141138625336828260863606729751717612864211714709422524408990475316,127825732570982386796196812876965418686410154132972790294632322013050835275724019470574645,422939871072418847295054730573165469083133141136482445881930720310,28383014287976490574160595786591176288947403400501460021410256111356027959,1904751845761871141138625336849218432558199103640761949128477519668305405027755064,232513653047103410783523600688505064127444546296265236272268018891981481780281,3090491791218541726875045971512552486647534268368983071280918106012233896495883322,15603727120481248388207618759468791409916165344198011115086619958582058434687599322171,290163449374439498061227069,302264220284781502168409150,295009779797226828402893888,2337449635572706761707644036161,232513653047103410783523600689235814956991057804264615785424094651654481323075,2436487257009934314915255264326,295012731564438624505472071,56377825827973983315016,232514868199307796467119731981166259099666411509077966223208767108099574375544,290168910709783553533027450,422941679686876284236527061751035386225208996800371263450296886395,299840317266700586930939005,295005647258153567938290814,3525799527258447132141183706239,37634654943360616014976,168167463429681738999589263069462963334,769333376291936175813336577145487919655770340852016265,308312980876996044913452171,2109703727635435256167126377613,232513653047103410783523600687043562451993377895216405624092239818395142530190,32765309057824266593424,2139382853850607218198875579538,2228553225847157128277437031571,31732093114755835896982,2416724952245188803124070229143,1682441102953482770619957652218176937108644,296219591114641966700995750,5575817906910601542046142820508365289637422247,51628672060497167061423294374408818312406856255965695986410664,31436620943808122168490,6302295194155258645043592610555317054302311791323300275372,85080734133488140559410610212701119670,422939870974342131316692803796798130102721145767772219757022192828,1862080660191720613992047617213,28383014287976490574160595786591056484959553440815551228961617685090804928,277154422952952317414041030264829387972,696981374102545643634264981916586035651781,222469064811362123680359625,229721881895335532666102988,17850233959724215872836854306415824,297428959638095574791595225,37635645818847963882715,3297028567968916704,2228560480287986919146734953698,1881890116605854540605524747552,257527913670236370182448465,28383270479882274655117627583390486266796235788676725040725542272960341337,79750602741546547682414912425040749467218330604230050352080219,696967412583883564673603673563082477544796,11062476454302542704365713801991008928618718561,696981374021653717518250292483452143019366,3464723423423520685978167973482900323702231848860005131928706953291115,20690514090019538031176417459610988,304675872088281060769834349,224886766930850630017000814,51629137972070318842196368308340050649349839004666338055857520,3464723422820918958296816672642328414003016279408230145011346528576881,28383014287976490574160595786591176284960125100962538395016362479101879667,221260138991747494505653620,422942081593164555536043083458766206654423709717686773712202016122,36749301304219057399163,15416453767772203485967539201746303,28383162621985814998427701657857209362751841810852125381530084941386524032,3464723423423520685978167973482900323702231852488553514232467613328769,51629113407228256297819827098361651274730648233906216692393346,226094661426368320423241093,6302295194155258645043592610674216118177580038839061489043,1254941987154614411528158740873052104820968417860570272022741922520799955009988355598084941207,1904751845761871141138625336849218432736605065229006924353615731295667652688815512,3138925056691776361735027753689613995559418578805827118498,162180745131974369380677215600582239659,67798417171256920748978227516539086253,307103758792315214134289838,301049243086313020036261295,696981372966463282975253967034955984938416,167496926869123212902805964117650351538,3464723422820918958296451297232997682115459035575778927379485778290107,232516304045719525601913137746923245334402598007078005019096914093144469185983,297422908529473087269971392,20121943073167861416947005238060481,159521558894413717665401239509644780995,31436548934595548849647,3464748115232804167404858245881361120686052968612250234209353021564401,232515309911080573081406886714745503944243080648178916899208560180624258016763,90989450219098297263300608526314921352805873296895]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5608412179812230585297627206711451564089914791612755450106636919889088189184395187564680805240016757202234608842869808932945574666691757345616430215307692267537057659500300115456904265749764507566016844572535721746287479447032365541182012605987412330186859014191288153838143067996549839516226227803971076818828631307115278927306963454610030772047826845496347975458825129288343335361173819551331274856519038066939351563355169785166360052926319350387564029822172835632557010211477881321077931862955213557651772634329612544327712128013825761488257351490061418374751714715020875126720519082203155189406448792966290310135355264683366552202731923719181052458767262321886914456854061143376164078701995357375330162269889789258865899337658102623848488152021231450332860228202392830394743126750069568025949437662815308815752934511298875379545425443563749125611291997333355246720979937847155123316898508814482921490065596499889896397211806707413929715568577497483139994695950375499476665591227954640647079403603430139740605504091263241816001919658918782932354419244613360025335698408395332006539169180091207146746347054870161982697841795350112055681716741805347166654612242522560058191011425246525731084431227390648141111488522152705826741912681409787632596969700200456056399860402639097031957101202764286382844525310810916254084220363917946145967840277112345542470172444713468940627066934924620346884179114648149697238563282218495468596272290212441664958419507551429071421097755346547747627219818402091262200203559991564957290209640923346944825606220480702909863104059224433359886303480669265443306853420295244492743664121877876413929439883841561515924145752561297344642427469678639324111877162574079784542091243972617017947801887006073336580705192562061435525745772893983338116399779799544287328734767217224961805837136693771044648136332195061302578621238218886433629123859961790903878880297258273464356795460778937402941281313523270916307622076860679351643926933743354785551488615897035543880307391733379324338078768248538452599334492671681945876105534905264139948336587952723367197963487368935829195201557955293068587318646981177295901667739921909304595965858634520771302733630017385310385397462404048819554117548494303942523463007291422401896361102878038855773027091360431330611175188712000935939447006468820835240968315601632528313015462284062424502180699481312419184893000207852087428952219955297921595050921314502751349296084777622381966522680864668047120415358043054041865212924020504626160085103811980097999650279108765821665619472278321257504034218319065452065378093209560303564122117957528508124684426569238895760533591777738718490715924836973277961047857648659801124919790247248510580605817169963676408544643895189366529328664945493019711916367356117012725184032956237989692989705933376368318788235629926215562952621370692622109152995657640901003045477126546303925441260514350709499904803830382541319004785847248405038743354714595794263921145777273641957029638256296830052168619501231541463002909076236862124373509241856693802665931930097859827355074986617037943239505167316312559944298773504207796661910959136372186424317892438294133314295270529348874880313019007106444370230034845093117641299082988444506910284041253619930306675131243107413930090261644041977793844794979739534224006654716103477804968348601818417271241005347870877247902678076434712816508027828669311487791245935191920298)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [232513653047103410783523600689601859464923594785976501165932786305818522822270,6302340107563948854303558985070853217943629046028097070742,30992789678531565876379096182630039,6228816243121226863909629223116287410403103902066188363424,4107749086650345124,2228535091960331296396007843498,304685907117057158765913808,6302328130921934438696459631965839466382266831189524653783,27451998048306876819161,6302295190866210922362874908611892078693779636673026762458,232513653047103410783523600689236394781802760399316003860243457329087394293469,84416120086030929107583693624746059486,275662536672268804435388127,24015472387221949565587707439228642,769330818173231221150112791868410198938632849492059876,301050128710209930880231141,93911516552096331501154073442164069750297790293740,1257898209219372878658545166061,232513653047103410783523600689236394781802760399316003860243385264889844147952,31436548886215157982963,308303683627880109984098036,6302367045962128137506147315389689844472247344176729204469,25317308753662293826560376598630829969885269903300561057591377561573009306713489352438,1862084288445315304944275400449,10304702164983951516895837552584452,1383027183804109728414181303847047153002246,1742414550712543311365694039496796780406541,272039745962226158515562256,16771489008522971760387644430918588708094224145,3783299521305122723869572933395,139218781199998666204364634943507388860629688002330,43391986529249443347152973911657549981495967754515667469248295,6302328130921533014393850339279260992625768142989283338069,12750704599532868158814546476054010913980391621886109162881925180131773999240475000288878233855837,256317953139404413196347282,28383014287976490574160595786992622371621696423021427101216848584273700755,16771837452346297887205223112811298513667532693,422942081421414292863441675442053676596612872005117550846054541207,249905167870109046894199469206602000280,696982703574217560394166525173456816285597,153191160541334767032245940047980213943652334355706539024976270354295149422254127430444964,3464723423825255197041088352855370193501011100233858072878662924150694,6302310171989458104634900292641436041596917902962593146791,297423793973223808626894760,20122586822542685313665974509643689,20609364653030325403840710151120810,72450228210301701258760147431847208876,1047148401221487712634444291093040237025834048031946133599264707670330015991540468296589027248,187009140617200258698811932921964104657211001399700722797630508122236392963491766821070769,83082023777144995233395787315955771315,3464749760737459667113163238734934271778734178256663953120619377502132,28383135662045174380399320890898169518625047499185366543698035206450882486,28383297439827133191299982385706905569527509372612366087364096765715589060,1904761800730940043233527910197212915064103696518593333738306214479184982325897157,232513653047103410783523600689601859464923594785976498747933573123970496997318,575675921575036950813661828343605997202966119140317988088186558658906066081305994535241114969125281343461,127825732570982386796196812877568388308817632816377885804861624053695614195988182210652134,208513002912485083647632038610975568011396613774895124040501963711435973390445762299619190353618291576960942559637569402503899122,224884112257237610619807733,267797589658715420063300634240589778955192673016742337394904580162034385332219,2337511298758410475642043017212,17971592004933534921279522626964928510397107452220229414910470994726042334426062530559]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2311550228250200275056604088245614766941728346588391888903887501994846647957424786055532013120861718970202898406389413627658264912367783127581839214305874251199016153092532493192936818890487675131586400542391834096859171191702015120167888919158166870901965510745765841899244501887739947177773409955686731375655196722787917133510437183618250744648169953971910587156541023720562070227770530558516434851239178048443301007814171636312492840539788451333845729535522148467980243199169065735746185261865631892323598331383665545836757920900144445708435798191204632298243724319764477093443154985579862908001654106384422154854671662484805267312167805919426996969966105655515052807569209668340147947294622581532250855819441084138470786578642956882825831186615228688558929342655957483806762429778974480497057433266714439343305405163875015762161281066230775864418251724096081517525128533671954545045803123012628403774294929335064934364926988498357460864425825911567350896830183637728672544425120894853038338028906637552889474205225711532423009532943299515453286412952788671390330203754405861573920221546826488578715487746568284715407887394133558747646448093906433955491421115264298294790403369355313079633288383907425965197093438603959141668563912747356382127260203254201781302970445650910147543153130923291327315449404102950536914895054603413204494791660142608583176930653757201327156045941484200160031537827837446663074824605495591589315803472406483477191741790204024634090056684547829810556152837062809073343013848468399590903963925831254066789875332739174734975789407272072504191132351544388211776237752585659665388061452284067809846029992809897241056568405240417156495703982211892631076074362880508837592374765255397821122688930030782579962168809015763866487159781813434569521456539688493883425691491267349594516258224423194868618651969879429516875081851535484215314966707110365221789833831439461311499918917513553213314388229486010664033411242161081362517210633220513309228407891878078255463703562218822374749199833793836355071465534286599362495105910863887570555831249770113158517399294811569509696503063355284514573205451623004627262508934013938673756137225460820301131056405241484882204231464780950645853171161683609199653733181223817148729945183665553050157698635465195431697539722614510967355762273291129499427004035095684837417360153110489568501963453682189177287194334506763386040789199542589500446747393542543946249289519138941697143449227713916198272398225772522890472468138934925182770027999529983811479308577426779124542377936199472871076419497184054673263745895989581837286112015115796694407665022562133799248801698706587595136063548132890920605457030084929817043786366453266736760537222595032475179635586079732341963021024300545559739469199148423311023332566654329308213710921030819269304116861966711570566904614897480122880971157171536243678748635003447553790730999599297335262259753876352189472343004559753471641119707520000330732284145759211063509722899581140250931586394963053984431751667050753596504169909158633615922260667795624)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1904751845761871141138625336849218432736659538989929336317324126482128301403875380,18256278296236598025810060658616549,6302328130921934438696459631965839466382501121726388414970,1531977389605922400366281554548649303119342854493860475549326486218211949560520368669121587711]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 43794083293186008442529534946640711272510091577779077779495060218495907802597335629597861766486094420911880982555049537420528774839595364392540631424497233204973327602386281828062656073964773655559189789947060416986110249810002944913184225197741513267977881598399891954595197868744834565272050641684246837600393059331653824976006615142804194183890973635243271188692114981538110396973137006839188802275443139419168277479124110705032134303327031782017360952911696452108008615646386910663878792822625469068515575272405470155675623042130760991231098365194407165324373077169122438058884099934108710225999723937825750274706642290596182967083582523821721030726986700212848061592823129321238436885200722268211367165816902140136619420683341238391420874827087472284621661441166226919444851165386433446698465625364597800163868255017758127175500215477192957117848878755665228316662042527162459192874677493454751822812170112020973770358135190254687678771799811572797312012734821799933351724708873298702379485815410838604651567122212331281162833427557894637351929124047497562910977699476663684007329670497716745662139301874456659090628190424903767002078296096070341812341706079127015714171286739831009702762795400036340903492248556334010797899483530848622776188513200524856845193924257043840880872895833161894783497785662987730394438221516330231081725654347804455350744458613608573131467213503294838606653738607797621265889985331003166735705949501847311116322637940280759209119234971700870325691343363517067737314572407037822198749966568945172483306749594658865786399630792377571287542404295947556732007229384525484645277036081120527554418147752394468002789495388503799280464703563060898638477307121125049068226739569816709277995237786908831210169811639029355017655413889146946102060154835622902567295981683699476121756810270862019417807227987411711473857369902143924441294086508590638465641880846123095501638156562534539326191749368037692032749679503543853323255824415175011136769366817685012023297146298429394222674864716521665408801001683316089468586273749049259728559234199486443385193286053195601440715582677874164487701931509473199954103602076235325749854811946797814315760421660108789041269777572122955165611044200104976472893834422669383030581847424372929133493548578385323852397511423042478513095265902980448090389186267341815927704660456048635157086228307525553403861720981163432245344945772351965204089529367608363221802564595766462558834832660934103441526650820348237666708332979697581748058503347089245777115676295303584313873434525257025812469050469964522196612738590999516547630584952607265800611307176760498367394389028072219564574642358854045567090256141351859805149263507277150255572300334840528458686003663639985022502317170827015111563707278372720895363581501397)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [769327164419181450036188919917705012986116556541176413,2228552017807249618943146273374,89162127092199145417986598714728635054750955612767,139589017583722903455449925625923516366415752800864,769326433668520698865282356140091061252910505870535265,31436512846421143693922,3090491791218541726875045971512552486558260486242744269724300587651169851887790692,18700092839518404178740959478513209709918497846155583376963353858556733189924950583909,769333375801210891088248167723393837783128221892782694,769333376514943627798642808560845102382253955911821927,769333375979725743033907853163987863838693279768291944,769333376247334685416275330862416483110473617840056937,6302295204020796213903881990704713200209098995841811917418,36749967916137334844011,37339507038180726319724,37339525052583531096685,31436620998791220079214,33208012896797813877359,34831578539479455083120,151133585719689195734477425,264782354121709476276447858,272037974534283957713119859,305891440447448977056442996,305891439870876066513070709,372358007833314454061361782,259946208121448173377923703,769334106551931549235696712341164903048523395009653368,301054999191141112865401465,285334092911086967051561594,6302328132384908088552648239063576454151209509717697407611,20528254813192390703121094919105148,1267801733813949064304158616190,51628402314329690882047216725420668991624533737737355294714495,1257893373811242338514801830528,51628868222919553293215703944427712375643876678582019026102913,1881891329073755308344841185922,3179184781248035068031240809091,2228549596708515042955090209412,10385802025136883935279261779667589,10304672454427731124352693495114374,10385851615280202633383372511423111,10304702149267915897954249730960008,30994017786378045936772819428780681,10385792165142178875053005404940938,32209664899880449968965264942967439,10385851542738455350496855082740368,10385851610444499300870662751726225,10385831803404314033122381105375890,140908553385004486398664453036908522132,85080409446521439331226377345578445461,84416120105873029470470410794578520726,85080896432375420562882314982115388055,257528356446190115056691864,71786750255154611560057517348058442393,28383014287976490574160595787171077338522994878901245621326558301884983964,2290136870410212184107323323132501667476507375493171985797748606510963682974050975,1904751845761871141138625336849217701405781902367921268789949628359024284822350496,1257893376467573485131124583105,93911516579318920449072012462546185468170370067139,33797804233626825140933,1257893375286981864413713476294,422941679686981057828654660148891190125413682049029095802470181576,10385831803403871311273408169552586,1350402613011954144791298632641097609030347,28383014287976490574160595787304914482805119509112267780567742432053242573,3464723423825255197041088352937048596603065999029415869182672341314255,2466237717670549623838492699346,2387028899740394648785576536787,295005499630151183516183252,2545513032424336043826134100693,20852704107498286742609279648049894,307093723817714255209835262,3464771153100075686418943508592179001254834707189725943657847181323032,2466273990020326973540907395865,3464762925778450673852233387043225913436134863982676458066954650168105,3525783811222792113367361432362,76734430544409790058003468433990717315016251138179983305026349,4468072241212074799,301058835699517911549029269,20690514090019538031176417459612566,2436538038388404773580211792792,51628402230519879043264459662121454951395067824700411356687260,290163449374439498061228957,10385851610445533183256310442142625,264781763735840319162919857,20447046011898444968406301624445888,1267801731894731082500184091586,3464761277058913741609454466385707705460323323013420004548029837519846,3464771154707013730677933784134141093595997309711928937440640821931004,93912854928923832317414974207367342223666413972479]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 359846251439947495264775392174986681304713541660383028118083460912150335858452173035755127833958183358331659610277265352441740918819691143680610118418413324810165614948259051778420747723233214846411353879443901540853196047721025949641094396307180478652989008883195789361800251146718917462865196875611631067315252697884651251182075273546214543327410175411736005517531853224593420152212237609942843021213980608201177144865914722255832431362155686906049850892426684339450236591961336792999966398021175114608229244342242454949583348455424478955927806499236005958033053580268009571265912094190990158563450993522003693045018719680986207205099650831269190740297230899838904341901825029894568714991652020183807033305071701009954040006583462924446309256500813515294704609475696734271672864970778056261442068256002272961908407156204712921369288574602071897294911841848272662285121881903819050053899957923228775475369427113463552466600358834984654054249297960382240087409413342734856814751761568949591302539804428745862994102437183394847307740277868604437952955525474621923414492913862084224922841379688391859086586212833612401436271287065433330885570856014493830479254059454671109570197375745741999524834050143281553173739223505400322171736289361819259061733283432938658193221373003071952355568540243421402759663714229993397869013497825844146815932256302060758452803450326699287192090319458194506671578810013523581121366912727012687877126847362449570281494958997057849356768185795569592861609261980135144210772302936850050264022150289425237680810979984232068685984190228420155703649620256683173547133972620341802670571560283124061939617003698333482520921155250890925050522879425087875125868651874161993869862246568642836644606447615016418281352964591486881504169960535456553270217153631589087337971587463150132597170232874040806159766321055634208739386875026066789763285457693260097376296491843731980627822839136409000959115241336371946912078911645261159840469672974246709968355442079062918494713151921271876429759828248301851595876082690278727822653883405477118318498951520381808127709813389521795102592602960332012632576828261658706564863707737426689011230812034324816395926665374027229078319626416384012380957842104242129869811424939913175921926573720209805165604511836176081605635175697239922007810528714308270811417020965823667918277502208779225961954579767408121809513587694290553814397481674177467444947616919344634999539258905346452382888649596952916339476125130897083841890079470695281759276192266975997884129930182500487007009790693464446052186790697242627630805921416659375833909644040084959781059814711559963952857466104453905731234152729812936289467882303635481730368423850142094080500503171743094490883721681143107568489466241574338390207027309133103535392702061204960450423246140566584719333172674260515177606901516052662137730429910849239037792143457577147970452285167178862535488384607336547349149763578401757972522644828878598645178951695629347528345375509261222021834962252800025792725976341601408681983640353257289391737828878522622986888573370517502333732402161830277539891961189584035364207164284716136808326503208529307465157156861708110945007791064824007721852695731217098836530103979561)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [307103758792315214134684794,6302322144611763170987589433284478768753963842667185220751,6302340103544105793140742836157251908692097059413961256093,3109852884902137712962876288231,25962128096456822802554303682227432,85080409486188720408187519901994626381,93911516579318920854829150519234038344839247211869,217632033277260507711712606,1285060426521840917223159052494453521689955,232514868320699967910792507188265759505231156930070470700169861102787626315111,769327529794732354184262863086917963426153369246674280,307100955878227854523051370,301058983813968420764691819,276871759909884330202279276,3464762926782811492397403137578448560035706818858745805885788210376046,24339961226686310358480019850046835,251482546468226288100486519,28383324381670638937084590095373440187602084197087063395608514181555596693,3464748115433671422937232342507310590209799237513273313244998156987841,90623271590868665393208346591826193787883034553803,3464743176508783208345913765026585299347642601640203404033696996830712,1822447234055403237280703491577,3464762924974687313791611737229953606364344082136064015463768294469114,20122418451814353559889599899414012,11062411082869710131006878246054514622131908093,422943086052041860672853585423537849858826621749913272787674639871]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 270404544005883540782394043159028568212289574117910719754268417549307515122421721695959203066864932534037394700310365063722013061593608839598788168405414556270009519940880968635801865441969210667891048107640765033485787629201337621114913470124023893307109659362978509167849639319546881732823185596692923849466321895785922302042233661382148265886795688607503175638533405486002594890858144146919982193787560308907885282778468753632002270924495241050157133015331849859814606923937232992881768224824481115850072276825316546478007351515502551636901370755194757074037242699017957013232163531905871465773606034812973365894245041555344764577789000511622677740056293980561756795202773710640801873673387298455859301515649622536605777055452517115163316461243736845200852416380610473314083319270794179916047372635335398626595208022279083746358017236187830830432578220644299962339206135493517480553923734917646843639387613112634173221092246773373322863511417085912985315782934125970160047516635464091801464106532054099927630090961578497735704943377738671711250261115109291164854560101590209399968954507838111194671308506742306376450114815397105096892543945554525104545502266520984752147674379000507494813748016464804390978050482679341856829614615027711418158062768377280047804477400116697438164155859134160389824317928803577336953098500110912053118870401109745889569856114398397653443703230540073708556544578829808565091815241910085090271045067828180406255721274810767193467647910895854148306387995790018161683274268744195253694189431128516625435989205558929851467510082863238223282815248438476230136282389122433494277705393231192453169856057246952071977165129043619307865774682074423422886644375954203079301215336186901098242572629894141160473814221770974789543303055405353454348099804317555378901354456333695119631941239453744780469071440124634141673018357935725342326661567334514109906694846877138104972508342333277811329167769597343756339355866796525391706149699827798346595871830172576495832486938396780898305035269561977587567640251479956024671119881224010281935096320979281355273476305822606563691503116325408100944584673990633833582293690496683172337471557122153792548673261457825131656344180301921747863091780081898896680943146872835420572955226763763666228370651671953566780123697045675325375729393552189422268828961343854654690790046365958630072302488285683672936954099162804199808777276481085103993536260029577485922594131568620019855227639816599487622088642401737328971866951545461015871354719216441865824627050661918243358684139765587863826775618283124613027118736751897468535461472214029364803612316043333716755276856682781383039852845478399210800095968806573559715428861698244417368053195516113639214756710540489525337085882058832106327087976812402565439205041268247355780535479225658636699815870165747966149062763556683762793697216280606569336621091067946005902519004527774818467269546788551822016341326256108013750798594214839465822269746432421589430365879051300473081365603009084064313329)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [24502408619624691962260516243975712,30911660040108546434440618560204323,295005499630151179220856357,295005499630151179220659752,3464764572889749879886209311077533597009727999752323555224190004276802,299841055262344398929440324,162184964408033362116064822512645713477,151546921076557315087465407751392013894,28383337896205997096390251966726386323231430190698251288902351720161783367,24339485793635942417332289520447048,299847251927201284311264856,268409131580566560356216475,166168672528053819742415013560416153244,15254075620891415865506705872924318,299849023030805142542397087,36159672096968040820390,232513653047103410783523600683754202404533040479445955897669738925338789031592,3464723423825377841590457601877087974541609418557412482627825455902379,2416730996874286876269943762604,24339961177118580614634365438308016,6302295190866210906025997901829502822962629661053898206902,299841053190673176907263671,2456226583180798843547056123577,36599511303498198396602,299839282303239898814262971,222469359995293901565767356,93911516579318920449091824344929408752789300227776,2525627403647438611418224438977,252573441607618231214372233678394142403,2179031993956508213441542368967,2179000561885234268475746561736,5709671416650001182430174320750046927195123401,1904751845761871141139027169514827045018402840932717583584886707444800017399066315,2228553225847589487036609441484,25475964284228668315058909844975309,304684726615631593969069774,37191879022579613085392,276876482852898320895094481,1047148401221487712634444291093040237025834046204890425059109554033889567200673996200597401314,2297888753102746234886381809379,2228552017364383643786481020646,12549970984436568221783386968037211713126082294151783173329036370610342524144577710318205857378024,1531978879936104519260667354496729945449961216086189614480815438311375216719901830189152415466,10385831787681637027841510403780331,3723878398533872699523302993644,302259497341767516307959533,1241473703035893676873784233091580942397168,301049243176385011509767922,422939871023378989987569332700549355920682599180515408982087872243,769332645050321443581399471689805511672012276900343648,2436495720818981294821941751649,30506011848043778176238358417944418,18700092839518404178747543706380468916452567093563348239181089370022257825510933147505,46493628115405062927369533217372045432049106844403103572126210407185821639,276877220794718876200480712,297423793991242609478184905,6302295190866344743169613546549464913054752394157357313994,207956492793932798521290699,310731571052487992084410316,20852842767664494929361619251605457,114733454310287781233566183637665365503833002553299,20852842742269082823189064524312533,3464772795591501610917262689625471955097411651414581544994078142541811,316485243688353966473007614094737643637310129511888426231715323971406268613448695050423733696710293779550135160975359]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 145003165921383729756189885349695587634839798489570604734198453284923044561480453931229624594942253335880486778765716184979539638427965254791873986477922767610168173381236907170116913631508778753434577748532071441064671317838266007143274351419759889762329291766727527027958601052592272396079456081020448343196805164037544693471320031242498890750552250234029782860714330860695123485170521453655883385733719154493580739050251652838615203058159196356835640593087440566588866025520861592815714468034753627028354522776084817085506662618849969961996676329542808859835584166216635496556410009517925857438007860794253512433688469678110421054115699675341101571502868283892444491149832638656327688335076899288623548257388735866408555484765075159850644883366056116580963016646583137834056860073259592247769262644888683745165761299961080777414328775727166833292772609808156675671062804200172536878543318623990262505672967763837745443064684850370372113726927315224069100596852095725171540201221377685058827234582159145853422655844431946159282692617329897176349406023473291766214212564163465182780031254418934985563926015411921195354054761845777951347973552844684814384702732981532349012564980599019481200822113563035259130142618676236495306366498817642899414347488451363027761798373657580357544824442107194447703411257689475127372849554376619877291947275266940859432892682258932306223843619783735998107885875760105915714926519394185195671240353471329767024034766770025068979980026597535371935474038368377969744975662603509020648306936237614294639534219350793290019848305069798519335569079033725501081212969093111324221100862929518293485278101542828381651864090698706604854035197564107374076818802885252542904417084017239181479506727333711797856935317005616984781894668832163642626836959741028785863776496177943942817470166285852609136932272874720460438738797436848020826118512469794837953252917489492084396682830733329630017636134506773599640974049161865853590457047521976746974218864077796571803337109668857790923094759746861501216772593145732892056303995654803468967053524546199828805712878128769446062218841237424800577415719102397344170727594799532757986037340135904457432818324118020063738402564835255394084189675913792156599213566138746473026660610415639795440087035609018292138438960415055087710595773727766917784018665052346356136360837782250534198528287820049102584412427049328063449493449240731234730644215174481523127237564195998404834165722112410062814504182204297456732426143910600593147531542388421838195971493680149488138881416550474593636145369913064997449516567331657316656860121499212737646494112310767476474811996909369867639127584123696205629899619383088143634006282217148289680250822979987438585275461206857221450696480059312403415370070408522431807504439115913233310872402317704023336721334187151873093884450021241700974684713702621452062962848169872536364163150514348871378978793035190736337819398411766222322125032657014964510446021991602632454156257459344253791293576508244302016264369878441556643180752511193406615432052687872047181452694381377621169)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [769334106551958771825699493863499801141853291185221743,20122408554332763957635283871379569,2047347418577496177410013833326671870898291,276871612317917347922948213,2476164204180808097878546821238,3723878398533656460770491019383,10385831803403870842890248682516603,6302376024697437237819182782276062149680713055359183663229,355440572648317116497342590,19797969280834093634738913020620927,164842770639434912129028972096271986817,276871612317904150830624898,19554303001731214255016497054396547,159656362614661993380265909273888958451683720228822729124693672529994077931863852389183625,1904751845761871141138625336849217701807380442842655567351466657921002815686389898,6302343101084856102979401476261294438596157206862700523659,19148892559435392591072655009001612,25385314061759374733455,2139352630262322930508833763473,33832327020621847998572786104053907,696981372966463280556811977941145063796884,25679291031035611230357,28383014287976490574160595787171028337199491654538929484180411379732492439,6302358068323213233519704703655155377391922465854815776920,422945496777867321660022237503712383600395069727605898946819698844,696982703249649497591336151901919766655133,3723877190198438969443599298719,279289906697023172663292065,36749283285416058597546,2505885652245102110209297264815,2228539928253491229706305450164,17039076246625870066642097822871733,227305653569562776970375428,769323143416356296368853696770751165550620045114388744,6302295194155258715832295357469245349972494804908483326288,3109856503562993133414639055186,253901431413351854534930772,51628402230519879400098163568388057906974677549929672517923160,851173275935279768322285596557240355498735593621271102534499855850612366530217365453966005913183308362148,51628402230519879400098163568388057922697649216696174343664098,1904766323859425841340409819861910851905309421487695187849203886345931628513374719]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2786637675609655901707981772140932528196588715665368724159011200950232268889388902655488391834232001281411463571747840960892547798939157709907680466146366599028530087416960827383742926517281206345855884323984558872297447168944911173667869539114390635618370381831005743336258807246019964022266796027484988582577532795198996176948021070883656547188321737659342634393351436301506089033738693474816419970361892352708216091492358442840476908985901190031093493788048857766706239232092352142977104348467338546689095902397079143007418159349323406702873199593055494481750445813491362723986533231732148864884228798013525982345840994695340169736029456688894981142227719313918631327074472310011054379611044901386047630902819461034297035899229964980935681372068211858352476741216770494251363195845350712526015228803415478076530537740892846870998586822446682814778636130106326830579694144285586683531867414741219453892706343670300344294620787147260681103939637677298549582842382331422042111732928274565772946256309743665777751398963004601136544503631544299215142716306536211803625178903041459815703826668665903001213622344754329913020812751774774781909255819960681506291360467595254490565360432200406785711914348377073264043375060576168502529851634877498328724698242117027839996544337224754952964261622509246619763737606074865400013907493562005003092482372501608416801880166286529100718657901595904602122874468054449943790387343853352180370165952464195682370256943461061374271477758050787037395224503828672808223541361243838315889101742927787369544933919252467533701441800478978774275670892723558711159052596279638926907770511805282913331079265504389452136885871349616020361805437897578124226334478353576666828982511270347286825273219619931788904882551987961246050539727248257568963247295395942892655895307896207096086702571082187594541512952284666946985664906791393294619338862125248286767307797900626091784415006012909714534585177885493596629675063793231696029654899446535695917379039487543468892797925195120389922559148229514534074376080172812960674114660707529934718898339486909897316200496376664023654638693286290072411734324946882742080360794285558529389158126496133728085451987750487474888212845040800549431274504109311404841757197763755775800182545307656773871229129189963007831439062545907948981359388522125654344967820709024290696784860426184599753936066388084382264088282262411958564511599879388630125958521245040176036931366673000427286836687324869455793116945604418342524472899702500446167053420963759750669862966774666368574702624784084067480201774789700281734983253811555440074334171218224483022735484843100501603650119276148762993698553539847271394846797134606633059265330549182427135224131320048388730079125713670125378475869619072777263931107464986288085533427271304539997333977338303759842054094543550969265559684046582851619229899770285082725691046209017312837849883467796273899545301690389327142138869117853753768974364099404748160537077)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [213351479115628419907358341865291985496,232513653047103410783523600689601770191135486128866925068422401956820847637084,422944090461909240057183244346020998455627695729400919725886976606,30992789678531565876365894257455711,691536856232048340511687632346929394365024,46408252830416905764208795625849718115499338052212,6302295194155437132684913185977514222439048335733929849468,37339579100173347762814,15603727120481248388207618759468797400978670292891846349301941986627413500728101253775,137757279540889691803220888449577798779914090853015,22828642209829015607251277619956439098689475801992211998076756097207288307324912087785,25962752096817538851017276697522970,93911516579318920773699509686184682915734568088418,4169449759243347583309938176867,769327529794732340226395321960466300378959108921144164,28383014287976490574166583560628096454646717697654852575978455804841079664,10304702164988673973479291074098033,2060145019929785963570591347570,769333375979725739710837883508738810145260027453420409,33832327020622881016240913838125946,28383014287976490574160595787171028327892380259153717075683617559674041212,14318407026049481629844376046253218470037205886,379621450331966111025312642,696982703574049205384822085774369082192777,6302295190866210906025997901829490733704433514762150851468,93911516579318920449091824344929408752785810568077,2545496105098579377950799672207,2069087616231235524298863037775227822257046,153191160622882251497376737076738352706131537884723071302226328701579863904429227355911167]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2693682947753205404340731217355523912183198405671956948651515981845350808986882639061368592447968063833655061447192519170760120059432521223027228879799290288769716836411785076602758953230505674380199474081289117194359243418513405258593524233659324616518314870456142751918296037881041707899619983740888940901754819828366007793479156649065703729568006717994350150774825794703073430887399916525167000300024981024318466090533505492920915395074920481330187467952609388666490966216732203481747835288387506341306744886245944037767408404619413135388342359360219472593966495736036754254034145492132762572075101464321516251337883296702607346580297928839432557834804521154573078836718716982406110480607747001791056316884452645375000633314928623982191527310523943440943727261937482839247411783230883404177589947077713072867469058683514617189351741900251316831024791354687398969671358461480919952432283329492245878037362521467665136305877055876380989987381774143722754301398350692916676425729563696923263429981577342684072865832056664400896104013627027875748352726197502323284556325387080686660094602950246386639154690705151145436421461887372152348854310044945205239351005383386998908057147191336179421773824554344688770203669233907650238694273747004597398262495967156769687633532376384726761525377999897581569747316283131889606916409951979208729192277008437451158510418337612132362219734680892318935002524657368274803773885266877901845511352442895638102150696225042807407205121364552275302397480946824294807205509654593727895840229330548720496182331796990871665643730117622584806489054433200349045466647908222675653268527045220079685213742296650541540424204549224889560486100892857361264398824954401485799888376708250391855499503668543335112516968676136670092201271813630616639275990371831115410096889431709419589475756982447212999839672921030108586003985605688407223615445962626177134202517975945812828702984473151591949738704799650836399565606118363938733499627383021328947624765312124899434886580808574795815191590151300572926250879039958759211897346822716880488823832572381557080435069810563689580077295287657167821600843760631436568854889169944667783921037350850808184391336371722729420274331442108357583074783574069057031834627046618249166819346221789328465081335947165837603815636467587175375681534159913844914495430357261798241575680700199962919034961202900538281446824165959611365042124029477700163166325517203207489132855325270105234795991909292493375008264756413086264289061644907096977481147711429180568120174524325592573275181435323129565408342247292250760715976524292142745142999629706966670485270984981996890130143529820742318367935013493628243229764775767762779412364241895055865902282860954343665689518881365472922273919070559006274850266176183417782107893009276751481371763568155219208273453469023788735995930503752937536253023892827727579799871359063241580385922432227983642683557769)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [769333375979725743033907803633087517373217305556989040,232515420500842693838671207502517133602086722003563054988699924574299774825611,276871021986040802896426172,30830530401702795198710924717503728,37634745028553745446212,769333375801140109032858573529803427139788789192635717,46773449806549502104435078530350984275945426695494,3464764570479244712821520221532341159859342201456916298102068441560391,6302385000873646280575530396649224483976724046469425050952,93911516579318920449091824344929408752785810568521,769323143817813276055797815348370765182702613395977546,11463808176186391656380860896306907400412312909,1862087914927247936883016480079,3050406367900273920504092865873,769333376291936175813336527614587573190294366640715090,51629137927164583660112871439412682895315343186603860372534617,6302343096698522322965471983678511921816485558267778741617,56375537992777484187032,276871759891869937062163874,769323143817807828878254035243340622397557963962496476,20608195903425058517593006536111584,3109852876785516261938224772578,372367009952535209028400612,6302295194155437132683583957922300925812127631568436245989,35340406066717772628631490767372850258204741625289821564850544306784482797,9491261974637671186908364547375891413191855381657077725937665871428873285630649942603245507810924855617833930531091286296992422891088862390358586879]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 7458458663957483880496694175330748663829960931522637691156917904746707317354004113869591672018258547013825608373782239570079802763911995070880972100051675454444210684388563623898162353917450337808759796327624400925477346067746903250316727955520115729399463059195477255124670203278700241309248748507709032600742224252770512820116494619280992474022299983779818802299631218598912663689330707809586289515669900947167070254144776299140178343195001943985569330753740665399936143041054864610530661863291577781415207532519879811785653374814002023923661807318714112984727154473301042485965060165512988997486706679951431818346220988953817936738419693978540812296925571049153934032097498081226006103461599650062227333251164103805167201462473817392137315706808048491841565836906091270670535474485072571678860859081111305236225332962507706376224006684822077759928985013536275932909313465729420478944416762838920221576325727166438990674609405901162233294117738004294594390678058034054129996703440481072373047261065479891091843521060864615582009676977312909310735320356722267404800519266888659225834188161766023663060101657241225567455433189045565421376588000368716657772239230374195460054716992181211728719122853270767557171436817106773505328595989256383459692167965474890649677330288384234688555366774467819372551377957099311168387080243064082787796517816532093991820706843170060512819160446144262520332506598597900206795423868308006559341170196524381756197584170785867719377897889414454223732686831495504800393791221052474496155229076339164575877116281030978588688490169840108319873594928982634232708242606125915135805541021540907850056443648946785698018568231808852984387096924532567346795494859502553072564580708646473903062227685543615655681791892437960599427467913496897501631989307309339969420144766195533227949773413822259366367215339888916070685490394941886992008983319624529637541463549759390103550622096507401624028536661186306780859543042463340432372724407160286399521190654092483429742486216076541281718200837083700648924945521239175939083191031754721836751317983151337767600180722260801330740361452329672275005248156793513465117247536204732460274564384596126830675764231823808033264931146374415538743661247536384830264467077740334808486792457842445504188190623914046034118817987150168047481199518701897157040115081727361507207224189289587609140754640100455873319044131042857161675975382527827779167951709621176910116955506812714298045794961478297785578105147791678774308096240418985548086590381313359845649983405504916826069689700254764517157478022341056763528918838093917514612225914553276284555169997780991196519740840795320332643460741175694113428408772607027623083163032611013226837010214305073204968392589328259548642597436624695968121884002211065696414958357049082748808478622580183602622137707928794610487426045387904580802961216679291683535448523215133243184326360761734105301254504)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51629137927156910375098023448565083778836294072704844514506349,6302307178834461662877541175982638431126210525173378233966,6302295194155526357449096758128096263475332555991598544495,6302295194155258715829636658088760277506541802126243575408,422942081421414294690720119185702669010912384834415606984080668273,422942081421414294690720151854139446004672931439729648226973038194,422942081421414294690720151854139445935343451618008510650129888883,422942081666712356817644423832135237684797606485702012972605683316,422941880554158763047909595124652040086375139756978199390745572981,422942081421414294690720151852809893421004877318377920433828968054,33650104151658129176183,275659882268902548737275512,217631442927400348351379065,30107680711777067644539,422942081421414292863530862089294592532324843883244755353081263740,304677644146914154834736765,6302343096698700707145000493670284435353759558423339644542,6302295194155258715829636658148186238046997565631628621439,6302307178834461662868900950541888232963268844010769528448,6302343101084856102962121512286366672530508323503230727809,6302343096698700707145001061686696897941514972371608712834,6302325137766581206792001017216335231103728953930506614403,6302331124077287692384306885096780075354255305484400899716,6302343101084677588110175852600926078504452758445355218565,6302343101085123711904503879764065101149780103841302492806,769323143817813273397179564501709806011696914825000583,769323144397648982111533176984933904940311997849056904,769323143817780596318797926128247236071612728632194697,6302295194155437132684913429415944649387834900781236270730,6302295194155437132682254729985941972250566988297695180427,6302325137766581185008612622293133905956138850056219702924,769333376514943627798642759029944755916777981700519565,769323143817780596318797926133084119941691962742322830,6302295198905540461457679785860583389254805692906915280527,6302307178834461662868900950601314193503724607516154574480,6302343096699280597308865036449071412898754294842695923346,422942081421414294325344769747990754106280027635055866836094858899,422941679686987039754722451063344214048772898415393700998775355028,9637101284108526921953604904647237324945626522204185441945,9931340427954777582758407533860096688200424433663437059738,10029420142570194469693341743597716475952023737483187599003,9735180998723943808888539114384857112697225826023935981212,6302331125540261369470396411162607201663308043541886056093,422942483425773294197014289414160179362389948095749776747716195998,290175845820747581702452895,3464741532812840371517403960142659596533957607069569924836679732213408,82161009807935033095727855563552493414523850080775233293858466,51628402311338362584300597944133964154629333546546297736312483,33647816052534278272676,51628721118314868926293122534703364581339273041902651932194469,422939871072430825398035598322091958457374587359013171258832762534,3464739886303946772649858436856715471718350307270881943946933619177127,422941880554158762317114153187408155403399204322667733587202455209,422940675350664480555546033491116221972590060628190943460298372778,6302307178834461662873553491975476642878933019594151212715,422942081421414292863530862089294592532324844621114518301463328428,290158726161244713024534189,422939871759003795309820129424804716349959225344446125639306884783,51628500409011910120709676577861590708104798219694420438333106,6302295194155303328217709686166591376764994369924675974835,232516414406248043747735644086149146724703186416271345547928697956124484482741,51628892727870371832880686113040739729366915074445295138158262,422943086027509947340420859288853433356366840118213435522364520119,6302379014562939773197178002372562142587692333383791457976,51629015327513641103989354780802911754101604573575069826332345,51628402269434187683350439870459158915269167041645700432836282,51628672048512487100261808725044644187985302085197155131504316,6302343096698700707139018075223606000145782829373822645949,3464764571282958958196315840730161703694736302090019181481122791208640,51628672060497167061472301681385412375724798766112853904897729,51628770128227102338731888382726552482207251881416777931208386,6302379022968046064255561588829755897723740539076532811459,6302295194155303328217709686235920857619733175629254014660,769323143817780604959672433710830305151362350957508293,6302367041941526736661070798903482969764412589971145537222,9735180998723943808888539114384857112697550122586676016839,422943688359458553315664924092838967984562262099124944018418742984,151546921036939606610116493107076183753,232514868320699967910792507188265759505231156605522196808802693771943572977354,51628623008659564119759569340395600475230675019524131668670156,290158726161244713024534221,15253956775020424180203468629653198,217631442927400352914781904,51629137927156910330474751656950907971813519293014837636150993,422945897899332269343823054240434081286524970357458301983449724626,51628794648155756415993751178831002109579163475141475387619027,6302307178834461690101460812368510374898794098629761349332,25962128096456822802554303413794518,11463808176186391656380860896306938193181456088,6302382007718293005098312330128569264446260170366995347161,696969406425897053925368457537443566368497,19797454239743702809986264134235891,24339485793635942417332294083852021,3109777922941762106782305302263,295009336624980509334484765,25962752094399687247816815367075691,769333741176549439099969873604350647291842943467698046,422939871072418847295054730573164738718280731926118514054802847615,3464723423825255197041088352855368198360705493510192425612231477180288,3464723423825255197041088352855368198360705493510930583664937156032385,188998433562839405267433461914551388029586908917542194629040440110593899623183050133583746,377257298732732144393926510194403379717716585493904075489018141830959386769284,22888972638380132487911049215101383439884870650121571556069916038354380859720271214472,9612581355454672700219871352212832383468773673575703164809,9735180998723943808888539114384857118158272803350391338890,9539021569493110035018670694909617542655074195710890260363,9931340427954777582758407533860096693661471410989892417420,10004900213916340247959608191163311535065538765603541923725,9710661070070089587154805561950452171810740854144290305934,9539021569493110035018670694909617543245442072459726862224,9637101284108526921953604904647237330997041376279477401489,1904751845761871141138625336801320272907403391786928363057381531148702139973973907,4327494379948750105891350976197234523547685406477430359527815604320149,46051916349210466844961732201465256311867542231120450474216273882081703831,194973537611273941188046552835515447380718544692755240918590372881713656248646896211343257,422939871072418847295054730573165063276453307313255924524294223770,232513653047103410783523600687043562451993376840402331453095888158475790989212,3464723423825255197041088352904372847854992417917961557971324195485598,1904751845761871141138625336840233485198172242100684402177152454308981521189582752,422939871072418847295054730573165063395312479145810627629593966497,422939871072418847295054730581806262411519806834337924647541323682,3464723423825255197041088352926150919905968700293678477669950175885219,51628402230519878820197110666886656543857488196423271389673381,9612581355454672700219871352212843265277232035493045385126,46051916349210466844961732201465256313197825377717359997693795636565948328,28383014287976490574160595787304903587784038806580249984305250030608234410,5351972353300474418088697549503975835793127341750492102187080973694891,3464723423825255197041088352937048595872433780588743943437505403336621,278653097741580071728541843272942449300266770216160749230213940604809513842607,3464723423825255197041088352937039955809579160872769414008541526931377,422939871072418847295054730579147076183880810353855010309228607411,422939871072418847295054730573165469083133140546114577929187145652,187009140617200258698811932921964104669184718938943492968813126841340707161409898266539958,22828264235498078454444816030513196370750087739321434713614217016874933705107905492920,232513653047103410783572652528665410768848003043544626900533475223620224858041,3464723423825255197041088352855357563400815330402294186344050262685626,28383014287976490574160595787304903593769378108406079300135546002428704700,3464723423825255197041088352942493113743168796004157937141017310377918,19064343256810728379538358586042619504913949068578857308427394754331404777713941952447,28383014287976490574160595787260302103372316664046556358409412202633672641,232513653047103410783523600689601859464923594785976498747490707153212415129539,2379065194944471022192625839619173980529363754821162231032639922473708620577126341,340173277405336731780339443980998383442900714307907386769979212725204147812295,422939871072418847295054730581805532096197091258012921850777024457,6302340103543347453449841594077043205327881403597390657483,6302379020045578208953599549224267092213616968936564504525,11330156188718596917911166095009640615112751058,34535439787402737399763,232513653047103410783572652528665410768848003043544626900533439168434658392020,30830530399284500837718460707813333,302259054529776177244977110,252573928623278292400632431446867752920,28383405299359856261007335449614938534842327200645303722324672977493243867,769323143817802384361438094473297420697992413916215260,287758586387105632583104477,3464723423825255197041088352855365540391620525323961072331297284437982,3464723423825255197041088352855368198847651714072667362630325353986015,25962752021863400093072137554737120,422939871072418847295054730573165469083136767323573421816711264225,310727143599617568053802979,696970071039894946382862043457019874260964,3109834742898240070094595471334,51628402290382986465150165038844061283364499012065151438600167,10385792149422749001145461331376108,8950543281800608713409065436483898816735846249541223626733,422939871072418847295054730573165306823853894071479825045034153966,1904751845761871141138625336849218432736654088486719497551321385453294135899305967,22828264235498078454444816030513196370750087761101500606544571147624471921580565641201,1904778083551602000418574645934605391628676591140037689110208850178976789312714751]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 3348521744647459349412040819349769534813233595721837938188466397746045523643058584667413441912369039541988709273359889913806816491253060029500303174725261412438303974415504946081040240791926487192044149585432228674551665080229712117044183186951913928355154631559593694750538150953833023231551040887341201333981242489574810724000437309004344658878046197645857800843556433015657235083676402972416845715241708362141299020622255734665716990617178451038331620604772386522564287470264870891234276219038969855094348910614462779690989084010319258011187361966279372717215942147679553303272587141593319363982279445273760571792857058585875845382000905587390430839451890674473580844492837640847995241264716377897302916576121733919737770676230754921785104445662318134112067730813543682173333853986020614516309788393187484275824388330555736581197772787211924612373059905834969637476140771094101052703404277392630504519620620615971701335031566455431630599758783126396661940139993584426418450409967481993758228913140465504411046387662154827636960027196213295050207054172916116635821388715767030143441331363372290086061047602608876371019124429093853873628262137367526769136420065615949521894637761415303417984979152469063837809875302874701668752310651709878108623543172626814086872444520475906708923181395751840801100056924924966511741421430448225789681887783544896504023177499612282416801580968207181705257998354999562059461294627898929743550919283934534750570930336711303831280166684861631689411053245568651452607656401307858164125300925898189963705726082483840151498606055340006157336637341037782824065285588137996632603767902277713787668020695085755443771192984986673724733126648550257098307139613250201241109004080031901237523570208941830687001411909450705796579474131807359104057858822760879601456415979904542574459869014930672838476783254095815940448817318607051949436373563941716269426480766493521319247229964021243886939923469429117417139703109417639254750246936588826046551399340329355736061580490666469389722828717072647594306269686775049372137672005112443514107634066584888758545432760238207029584811778220663841394013719486115696105199510478905815874277461651439079404733826691616374526112982709147120612685059570630706819704347623996051410524957925133006027074905160515515063740286373204988348783067553228823716199609379369220046209522016956659168413800122489935836569745825870936467088109261310762968699395609803952328719041330380593286271192674436718856535205635626272073179131531140285573270145703541108715254059667757027863029494060821044777696042049565480559896319399605721742478062256918496663908654267195304847816229140140319579104882514785945638092618061700782480538111561927860184924405018401550335543191536531035432349056051027293254954851357056500936039699820589648044819875520215985913522734811102809496122933830969661077598855514589820678504256782541112187779881497581337626566861597967436118626473426924253003148157840925856514027746759309082111145178546170261405279368110530572356580084824891482229755109138772670618612134859947903283562481694739145902781971324847808100012276076090258454915461006599577965574100079395834999185704044600964692580736099530084481925062679960231409765481857092329777527541491927363246414386046959236714446238696787811602748984411481899141829777422679256249478965065444088050497480769358363369739416896999314242340955122518071078758588168831131636254322690031331154272032639331736490341260556193807150325159325965842209791869639651186816751029022220692187025657571995843594682292322283470708612885599503111632196428294988515004)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51628402290386274933107923084617223952857599478046178764175423,6302376026889689535907238944320940863844027701892817926218,1904751845761871141138625336828260863606729743076576018126558944819781607165671499,3464771152296778414552120882939127569248269031378692692974733666596946,238186281184089206045194323,6302382007718293026886353915502687083242961384903586134102,305894244658825940918253655,232513653047103410783523600683754693086267604452534278495436812573679431071833,310731423478434250561697882,2179031993513732310275813947483,769331914299502775471322118998309751938068373552019548,4576211425201862751,8999583139108317156876532541352708710611645901451098896480,422939871072418847295054730577817848247541198573021135894580869217,2139382857244862179753859856482,232516414406231588501123459169275923753735273569052481995378123656645775243365,2193797852164765109514912263605272231436484927740230357677266612523017088135215209,3783299521305050683868794796138,51628623008664679375468439459023879851341782204782044964501611,297431321127621364546648173,2436561008569273250905637697647,24339961177118580614623372737951856,769324972166845244374217045283107590879594949375211633,769324972166845244374217045283107590627393370242463858,769324972166845244374217045290361736201179474185992307,769324972166845244374217045283107590807537355337283701,6302310171990796241915581094006414537441058610957558003831,34093528557769791256700,37191878787283050477694,769328991564038531123020624995446775534004284171794559,31879811257309774592128,276876482852898336198146177,372364058581574206751160450,284125610047548080298375299,280504588657459513487669380,276871169560024179972159621,2456349906307218637911676467334,422939871072433818553522656479136715642286305976246596952697124999,2337507670063300966395765471368,3723878399419406489252126832777,10385792173607021534202577307351178,3464723423825255197041819282303234430498866901614090906872007338801291,41525058277018644016154717282836716728869716102039475924069721515578144909,85080734004695224972493117330371524750,85079273245348761317871070309357369487,1904751845761871141138625336846224546498777262670110558826119962112505046497179793,189993080035658978551744226410845029715774132148651737684669153706901741137377830055655572,156867727846904408840717657774124087446,6302355069320113743683766153200262919006698290585007339671,422941679686981061482096461371613068449708619589479476522976065817,23193426248635744238553046148082901433187507421862304620098897125268484839327457556777,6302325137766179689918629892115249169776266380511186041130,232513653047103410783523600689236394830826020626937702980090462639980027001132,6302295194155258645046916167768374643784643635399296858476,5174360963117194438887455758878790776087787889,28383014287976490574160595787260231314669976141212185314644280821041576306,4120019211990674147220067957107,301055737060904061247469940,6302295190866478547638810888294636752226470580303288383861,170824053231551789736816829323116067191,2545505776506883874185662708088,422944090094035472230885712068685848614417073520759800527542598010,6302385000873467874613942151713614638604649924803165469052,1904751845761871141138625336846224546052457432465116284383754817865537729988540814,422939871759003795309820129424804716340049660401065010294240360847,340167645148904300547313929058808034222574349333665286123245965882593234958737,422939871072427832242816149102112819046097040788717468117449882084,51628402230519879400076381509221130531678769068072484975458792,422939871072418852045425717323539501315512478124957861713697618413,127826704231537019882984205597042035777076005176136875507683333065417876950217653669378559]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 488807191251202067010997926480214101153434856373305440601800272939257424277050445920447628885229944995704666096634896342432411878719321098480692814326878022078569632016873666335524806437158262349422959349687962628836844197423675270735560071180050609336742760624901020736819079068327835822798754992033500320899881219585008394319515486763725997816768151015608323663643349622225889838585568729168910952487453088702218092072455329207169711960355333914556800609571702847247022385021304591880932182688131530216043954971633311850314526965368569163045833199861445266458140497123867789513080101921379855930733472956720439765020738524554750273215039788528233262365206785746068832033349617816691085893929288855030013333705634997314281230514179580137979480167935172264382553556497348603686373869256152509901416109086602183935518780402580013225138002986041415106310206338776344141369082110510210790851458606106931261885820398345924328700816663101102250951334700848704202457500630548028563605776920354920290535332376570763949758811182807736841549644546346048711684338336791871078319527923698353413407285900917079131870801018198324216531123737049265464246778322447147450362448793268622448008208302758719433017046788499484929688675236916529201565055394333774712538431321452738329211535168805776523028006485490805342367938501950112095949437310404735134695436200912521018984244601742452275948390922515501103323352363760639758833239206835776208106525399474433331722076106158071671552957212772526813804614727511552105601684518624467427513296867716143279449635688332558908021180098301744122385701422561778772615295333350572736427229595718481098137924090604508945669278799477774295393375217208523511334606629426481749243657915883548286876722931859306744419357369721322264278539616019283621020275373544597909312862956593228158745086263138318582884036019829078916456902752610400162390274776038013070831472427891947000996516574106705878340296790050792944730304256654644149599312489016270336948064258716902557165340744001087060091584273293355162359973162888261382771764680321960135368808541088876187056756947361409081921742085780430770866086999201104993818090549947046530159018783666376139062033674686495892035449334510327358695789387425931450277355706925964800426578902023532055135976113959600478963233565029437071380065105399446284482607174007135372252835903343780614719606107120466767964064775351216813981950418584474713724750447492418779538841250518975371204861387245752770189922359373888598433236518864228561384458268833346841067400298041040189280818717131322751136681876054811347093588282525924907539540816300272256739374133512266196651481589095003258645179894042009640649550154485132936388399049284952761484231787279227540799709535596165748514705081442741816123151876024971990427090854605995819902118518678335216461600943281518800069877852373704118811306407759839204148526092957328479203766628139956314222924643491740953796806713133310627656109152487538811491627219191815725321640829775056519771389629739870940466577714347767240437996154308161067501506106130027422734960403788095928861770946599560503244851565437086146215754874126047321870069412261330028812)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [10304662511008142319449672326232640,41634798687264506021003488449607960022298832488931403078912258378850155182,1904751845761871141138625336849218432736637754936758155943084461268038476694010544,6302295194155258645046916005469475268767015045034902076083,290413231804744997826248271437887448795088347597790725655532855419651069459125,769323143817780596319203613948910555269411016239528632,769323143817780596319203613948910555269411016239528635,3801447146244127421,6302295194155392531189862934220869348539063698188762659521,769331183548727668156833150233419728213107045242813123,3783299521305122719464814525125,305895129976396709213682374,422944893857329671742929207937332755494137408905161541317389761225,769323143817780604959672413903789677251914057152510667,3464741531808504165700763856610180613400205186442634625675796319353551,769324972166845244374947360594942539680147709000727250,36454819997761696742107,6302295194155258661384457950738606125285426388039042906844,64283824065553766280323528615809979877019460331843313353112292,304684728399037254392527589,696970071039894946382862043457019873475303,6302307178834461662877541175982638431126823118082430778089,6302364048786173482963253605548268399409578137262620982020,769331915280915244595734331495039099951926972148660998,51629088953161079164788409724390020986755658976922654813240077,168832401916348377973616664293560957711,93912497991788045916078752146993084341373073931025,208699100000771814407887902640000383771,2831225165319055250016010755427448552554160018338411552578043283009943892659583815,109625200910156179237421476558472503722410695113554,2990990087325772395229620812682,422939871072418847295054730582470146232792032676782961342691982221,51628941800664445994006888017172942568194349116357184874396562,6302322144612387684415934430505112844253035708968298920893,6302361055630820229274077124401730996609527834501912509376,24339961197672090489566136931367873,442483380261466877296327627,3464771154707553267885734059121042164589236139220712330044413679287295]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 7324162417613357735364494329489199954416250501694667628563107555926320354713956083840360945358902328712722519318421121957464388136705092717930081213708683753100131320057980947783249063889477443320976808797086814078805760786738743626819541780752864080307296322179164375648253646681407707721392099192677895590792156628534820272670730059212736131251641819928869784150531556842022392730403772772003687889921959399009138564059069407962013019682053437153691884529104100746122873900575412329796596654884523028920426867323759227662132961074487048238541137754069567909541820175181830858332502487356058958002043006929272598246287816929852515791814138645726362665140725944698353377367528836796680858385024457217383107771034679824990903731616829906727026508684920184101266677665897591846793076079966513986322320318292801540793651772203235613188028052671706336286331888385438436215266345984573468881528020212340400567880264696041375367197456104955650086181842093486961498989368469590609945946050149254872736887752100599159307667565164650819053233505102130614512694588450114525188882766493591963657688636456805747381796421746051648729682225726297785181884836503909427181329192979274652186603800967446889278362658887007173255250958213691414114335494615442497591699006945337160644425187968547621193699885289129985832257237491964157093359449097686971157171002237825878848854459617642979180915202926648519324734990744467217448538016480167818307652456119354440294672729991459885125404983479113436403259879506781151681746997631516657953444370828379466520139192943505796617852094652930994941180265719630070466624945408278840654032178891671652217430944619364741080440912403925494352405541837280986847391823901164034452160084807894971996604733245046550681802588965579767953986875092299697351674770074344870207452050531742480501400438832227201732754421209154309502172779117599699834145007704301577405119041863248324400252304148220467628909618235189442878031111354898666954165783993784388792552883381754660627210090478127718676362188905579661292268326528007415425173243368178903847744322792936741118882518567236613950072970567526757058860050046648484826887215214466566808621615965486519940914867254534256869095255575328501420149473640908056228825553182578400114518397101051869411412417112487154433174515096486121376424695637065859976283211029954984849315448397416832737916021560117848823284225318699325530625152726181742825979486064714857852876190996284463060743573230296068465988762776471372769639183326389860096313109394166513708532341295476205880143302268305199545809817028926589641257294322198706957563728028038598281779641795284800892208427614248708570444558654191729239293245803087721120904753136656627879024029212341731689942032431927609543945152382018733484309882595448020560402554835686643131857428822897820814741521048633124380841008618336889724907928441893387835058664235864750901847713638177599686633143035994830717629138190232382025600288853101798361034903190369297102761538930006460)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [51628647528583833246040072333036218213206766312100999229389951,20852545631824836641264523927141612,93912497991782728273780303066994711686380438994375,769326433668504356007804495911268657745657118659493320,422943086002990018686566637555119880921961893180313609567426887113,6302295194155258715829636658088760279425003185792036945355,6302295202194276006386018780937358050231663126969928957388,310731275958742556494413261,6302343101084677658888908172156126478886371104253143203279,1904751845761871141138625336849218432736654088486719497551321385453294135899307472,28383014287976490574166583560628096452652875664345258899739799918812118508,1904751845761871141138625336846224546052457432465116284383754817883560927275662831,84416120086082913803342902408424963569,10385831735697826784412456428420595,3464723423825255197041819282303235095275163695865043840156419979787764,2786653349059824030083595706849755416172874102174824414165945719433106642038341109,51628623020639859576150630381415549630939071415262458785611254,2971186667128732985179490139639,3109815400085126236027799715320,3464723423825255197041088352855357562832907861500047414473527226973690,51628500409011909942222036587244836234772923664187508393295355,51628794648155756371370472739697534581368369604044328787033598,232513653047103410783523600689601770240158743841440121565150956176646469565951]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1525661657119919607880556376572984667906095289117049230238886274867675535007487872882210862322355477031670632845218252630780967232079165127790046004646312578238571884224153553390018377673042578531991232275819704842516952217699043466065473617045800342932742986462134030119788779070660577722948562448777313220259498340282206662289266809523689563058724717008379877699531157057212438850489876968152727372057601919411006101627382178871359081144515932189968592999020765655381460946912762706429547238079883770705813545670912599439833019214158017333372107197293501340921327263164952549159799738461389724943428130925592745883249540925213054899677765602518390771456856542949191825892318507871872752607748439210901422173217632755389467528958943678294622786915717237568096071641089136044153148529049641541643728623288725730966847417391460554903630033519654271609034383604103921117137937635924210393261169360099724026465489152471451002878027428491835848380731907985297689030610995444343607392471534618683224372784436195033329859790052823053716186096978478442594400504871080119966776902999691102195738854510579997074795787983327612292399335589892653646763675282165269205747018750460359840739635695192801736161486673507617348552065095272356144357249661942365235811243379758689238875993906837908686563803491344661065943277419863065647644955642748389009701640435953119450249089957045625083261604927930285002195149829431841184303957177795611644884790585500509052448708141502510467007267973624379269019527891032537555802994819180882941056828251468516355034220517507440226072076959493101368603538174120698925545883883125194209432625434603266303253186058172437213086346139824704625115611998129999629694616371318693092225177740206181347101747639038767329935455042604062102624696502272102424688234168604826293104068707658494966263611097133530244417216777991481503718561907974211158253976162249549687879890920376355191930248890512060428989066775986012968371979187483402985790782987118976789324920566279389119160345458620875286120873285070681795625033301972614822225384419876353449439036607487044424734066761492104086594816813488602560123154319198253378106197344343577328989231549503694918061970731659582608716072868558679101064680757215926117591168542497352996950389321554325742158880252100908330617858693104515622480068706321319696832349146225905701440392457533429453225018004049258618241015792931693697480754227770120408375490341031642699211236549117743426032835226393708333087818667456257725635198113368630824540596590276438758351041576204966513937224534915015316965600212489352025385390088690623594139899353429758080163177720359709915927637401361760386578711496229860790232083532004091808314964701023848764820317563143687307459948526564788752283940824062894700808176692388864201301032844696918924702152202468953976198362327212368695541340589697467537084438163528232714491906465697649154315645939456)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28383014287976490574160595787304903593769377910328418869261203884815138304,28383014287976490574160595787304903587784038776866061821185340987029831169,22828264235498078454444816030513196370750087739319440871620545689613263571912880340483,13918337679323401243317697748552081036543317267169161534478460672661190120291878333870551904173578,102811064724761341358541764864352754999654953639538165760206136146595881890521047051549070840135204371,422939871072427832242682377302017273911063344435856901958356221464,272037975092747905303887388,2387020429880040892399905586718,422939871072421845931975875368181452146640514165322508709309759011,422944692793914713426778856516797325819462759249208965651659800105,2505862675569754654075947466282,340167645148904300547313929058808034222574349820472838052161642023351768890926,2387025272962665577913751191088,295005499576070600296906290,51628500409019584074790435338771476023467417355098205266951731,267797589429555875200472639299200443838448783530311013519161620064370253053496,307104350061043831988174393,422943688359458553315664924092838967915232783162847521979634073146,6302295198905540488690239241969694859405447625614992653884,769324972166861587233155536135599891987953855837290045,299840168900026480161603134,304685909206868138118921792,769333741176718237763316859349089431715633270072065601,232515420487367657823046120808755719503615395905342070655901723014244244700752,6302343101084856102979402206546882413827688975354062749266,769323143416301848531203577218701543400255770380779091,302259497341767511475600980,93911918172426841013832813834983485458106862059094,6302373028253392997131934934663368456278058138128824450650,51628990852494376364470189479404882268930313564225089643527771,297423793991242603572084316,422939871611908170091334763427071355416336361402535066575660432989,422942081593164555536221489426337194604786880320668084341969305184,769323144754460905288023196771944443550422475306483298,10036337252264988634854039911206729518101446247,422940675350625568805202938653082135177315931251279295984077946482,769328625920818780938701366464481041416259543596580500,3050424504739119251528302050987,1047148401221487712634444291093040237025804112093239406443896962002953293635667993854420467404,23204334446100956482164211436699342,6302340103543347453449841594077028696594732531966251679705,51628770128227102561772017444710551292164767032784984867127263,93911516579318921341606978588431815177587523895265,51628990852494375115465112189634450395146862709218539233132526,18600193673603823243459917213161703733929852912,51628770128227102338661102338679019082504049082031309931397112,15603897615292688566218626952306062403336763009879034755733371400351969885946083852287]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3064123682963339130708738795810945572735669300777518026026204030205150186282768416712705272032555549090352392389548734317630097889739950958645775791731688506999180626591816486642729348356178784774669345104098364084800169485342584279667410651423817157629407335689702049341270444250520152979272584923592377685822689654512738457318451851410604708892298874579553433131842782844769728581402900588493811869638027311135775231261535097827423195469147240594929048336593665030709232147409068068869331764669676009635760861004963251169498234750096691798467550546367023845098873655855558228742672112945752647202858731044809652920186070796259909319066133837804672052597095507320829540301202092873313266662535075379793102056758174720372389567502188985011519235601542360638312253447306394579003860485277832265716557580773819039839368110725934484654517017604530793388592578437581570101984292967138209275278753332149408925838645658900487108544275450991134354230247224636022484335342782488158989473462654747612953426974906999936199008377456534353731673138712474761310875424876989372827582474463039665034501459921431103565320879951292902622076953327015220030539017038405586751265223236646029431074546389718792084273979070462814152099008888547040642809554915094651275620296889630175189904749940742696012120976311650870283111021416931642485719732882636977493899669743019919307921927852683066318365834341139731676482249722615824025468141727669229530148286894663564870629729451047003363343469634257273121674837768781833322803453421573130261985885489749513154584472342425392147261899070946398516869347377288627321803592789977029624530935099956823760168503861777269213176022661168118295911649291515169764850972477821723777941937146112592568194579141886498047063272529257029321460976977270941385311142971811086347253589077125979046365104963788260298773290930263944555272144157789847573839385467521160758472717141192181638570747127195125296364855554704892118623311208774333428486563628906097164534625343986919856458797923208408835021595431317313124680113667116021428607738200158352065562509119286454783611638803506511027370886669848255103620705129743683557627029022680331344576501888674407130244494519454272704741773802559974322603443644727943591258589668214466487443640741182826385742708669475698741066197143055297897367850763229660681236310909453415957869940034512315656664253547353321573540854267019202926757616375053755666610784012765242218613596660924318640296100630863667019361667537218478299387644137471636095880987084271756149431852355998417772522825503753291596404394144443525726202706058643363939821952368935124228742673438499862969030603862936136169746884422241473738972853313071745161851599451321910279643347879230694623280560957015619317822656735055390383831338336273157730702114799321746069904127116101464887010827949301070383780948775854230673351838936194085308285193310219155758209593707336356432038063691276731839535875214935867684075946386796389184391094728647789913983180611304)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [769328625920818780938701366464481042064786686030954529,3723878398533314187198811390016,2786653349059824030083595706849755416351329069741386073439235475566620347070726209,769328625920818780938701386276363424639544161452998790,276876482798848541182443655,10714357137878395735832968220961954579725587334457175727732305097085914181825155108895056624664724,93911516579318920449121534905872924515487970541778,769333376470342137401581512746873319371481261104480499,22828642209829015607251277619956439098689475823774936428039172281271880073979758199119,422942884890436422358311750358459254599581803808843484599380099433,380875801521398275500913103475924876805458183764512299788990415114533054628209,3464748113022455171959289903559787950602327205148895196260398363492863]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3584226677684732900776663571169591517947927623407982292936880012010681391781037786425851190514696517538667711595428710147402095983656780278785435358244017542825721825221043337132271881526222644348793301192212458638821324833084021249645661469891034840853216868554420933494229042870985295516724537642534546626948531740408539804877481319395102902155698850924422116517234550649717341575449674639929680154271666340186886868476633674962233815913493371260785300664697635918298795510509195347668034864449282491831188617562377727466230551284156329705030375066575573881332947296002163688160393047537840649757631983431936330993360327755221520373035505811679398434993049204234819468470892307174420913172060984726317868219425192628795468371240535369915831075231942125209192432052926735781638759647824515237374759959614797505613692843237434887483190328916283695550315349834123836901994767280713813165510431887942131482561609683957404325927633946585963764889107171973064967866790278459977565759410510431911355289972331004629114811053631129274124633738127249920806338627223722207686108055840870598304320533972588709783995583959900947522215961303761924751171518014338446479134402098277420962970399847389946225541676694886237474751350499960460740138668947035428645574338860904100864037755565434343477224435870911547942664665463025750949844493607170647703658923123194346910215204005811892584383667170839729091669189442285393252715651791133160993917958839118304120106341234639539958442798109135213040129164713118392732386761819804158069144292529731665990381966952130507668374052938941111919330837361573097629751183351891356440832980725441659822916411572636301881344653345778386008662625202939597088390057451251864337416701797460160127391997791015016748839824427139228918350028657565837615754831138869120652616053539939658606844112560530313543801387209340822263808597604806293827382628158393539625472043364357114563905037433452167833181582157582942408031944964133028978135966071166003892276983996791322538123888711359408564546444925826735462078081215217886992665523032789395631289042127421603468195186295219123907345135677166006675980708165004482529811916822005139815242034663230318616702147574157261528784096788899069316089535991804146900280297059466834440935064622262738740769776696364183321818047926215637605482711754172429595328487383054668611387204332617029290410899474931358988385128727177261733934704232303303222909754482411956290725901016416506821535011067961383039023209811383895744154928890589868566215944233372061096319222552553052659017261141095975501277355692827967104058327318561919367439742714122915698011609340319271265422448849521916507600111304066341978343146555293487593623226960052468343497935893759975500145796661463939506644208266297405172197576625962720301311506477443439128822029430390083572791888)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2786699488504518506744540725092338757164242654269401409534855208333154098900255306,14318407021396939443587215975084964574723228281,19489302076985106613801990878160273248496726339888435263309013744255832072762522747527,232513653047103410783523600689236394781794120011665495645577942321021779329673,93912185781349948845056319148496220876006097208145,422940876217881098986511814488877273535018557046143928993458733976,308303240906033337949963161,6302340103543347453458483036531729326739950636081184293790,93912185781349948845056319148496220876007170950057,93912185781349948845056319148496437152145525228464,6302352076164760489994590158831556003699164209969190192051,20852813060731067408639526497731517,6302367041941526763884990435299258433851279205626721649628,422944492196378388572328845439288321149836229413320544810335257599]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 29907445417628435260225233374339058052796576130390427676623124564841350672047930810152052862396771417400475359294980039037290113222689079883395812862879322304664277200935317336208272550578263134479757029094669709843131623468312952288762747791327823399914612178750451273552237963334533247491718248949838998626762644241854482106521744027033567923354736054838211757372916713905738003238827125423921994878833529158552408975037040310175918076179137841993235023031639165869017040801947289825945727420297861388700223908908628195302607465148086012039210063076414650356477859194583312640517859408846943731732790242209418275977816635841668001892677784903182563369569410263904226506590212076131597380611153073945844315536118814923137388956803464781462171103328608965051213344162811854825017853261264919935354140912855002583759612548100154178346719886579309441985558510646299934654819319493159916580889461633773469207184317053873866752486166156583816763584455068695431574830492044653225396637329697581741335322101373686953730697432238746917002584903249438482041137708789396733521509452244811776141670912980195726647937527623866755611114361998971569538369052670684098345359079271912072172464755521303815200053266785901467976230095497873707923638263172091737151149685015888099706419409858201127261046805243577640640813632202208418517399613238841685641836474171769622405800739614986098476906259032634292364136615988619864270398880516853546765067570185040861318949649569774558181624058829228188530767732136513134813794168642770833838894120987502663134589255827590644200738876609292300393403569585644734182917741851025900256284538338908016612115933676935333673098155953048984147141896507305834949340533258837745621367198996872276225571535538310449583301468847051848143187237076002810925129575778697731412801438067567353765671730418633788891184596224803598693682993528786345934510720334135491789512651431464379297595469978432291548143267037170326236110830339147669418784682433356546829497390743220463894078204318181427853198076760862911397219441874598016267603992167588454100386860308671357953415811331955054805710493832848094578552620070842299311692596343174826517813849335438277683422551364632083275926976488946931264931985647394777500994533374595186469660687338960020259583497067240129563037515705067487757002501853839922335225393523283833100924029703836497998550116558370173498526450817090854039460149653932008986725857043359184425618794335334621680364887206635522585069185043589653759376342886221403292000858432355205805797122746824438354135845028183706319764150049127090624191237486007332808291688909584700574814078201333431972184683233373973445765719239310497397949450557805338835193237318745206522295880375940864075976118010419123717405832307500291194525788970225566932441014020534627188764178713477656)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [422940675350709377885800237345677131861570989450496868725848065074,11463889865887444927375038958556667587402712251,149212574650056473895002882062805328445810309676972377063791727504211026150455035774747840,422940675350709385558906862564304524362715520320657070463261131981,1552349239699449380123351811380823726962381219630621220110645199291129829889057512416718669015,1548275167746780407950814920004004970738372963235472502997501342594174983796163765604031808735,422943688482168957218877790901756553391137188449829623915477255393,6302310173452788566423571689590527366820699475119248295140,11463960644619764482575439340475013395190695141,43292821979983711467491033462092593912140103661821837583339924324916970727,11463938866548281542513777684500137762025161962,422943086076579748626076061117411912167175787797672097204904707307,377257299123705674526249123351120757759130629502663616194947140459761340040431,51629113431185558028884227179498802946666184857810746840761672,769333741176549439098915079361397615288850123016422730,696981374021653712682104292167166415258956,6302343096698700728927060228614113307216201269185615283533,2476164203737996115334505776462,422945697596071012045646186653661550497395808223326923494995740023,6302295194155481755958699210103982704398697084534555723128,6302307178834461690102125588754438724909339207305667069308,25962742190879372964783418978616701,3464723423825255197041088352937048595872433780588743943428708504716673,232513653047103410783523600689236394781818046521277433913096008034095375107469,28383014287976490574160595787260302097386977540486510698869036667928200590,422943085929442217405143703152644907831413456697539198587491370383,37193104124863022024081,3763492480381408793662777607571,6302295201828543736128126496755723760244681954313190557076,10304702149267915789861260262622614,10385851615280202795499763614631320,93912854934396266653636698136832593557209667126681,2436495720818981279427164620186,769323143817780604959672364381349450412556646379472283,28383014287976490574163590405274831873775308813775507015762128278668658081,3464754697251131630729828068086330351717913637277952804865490078188965,51628402230519878820202557845322793341970991624412822741403067,11463938866548281542513777684500137762025162172,51628402230521340990916690547805835187432218744954070663906777,51628402230519878820235225617485997194866298307607936386418142,20210753471510913882754424865599727883269014426434117573635874234615940583,232513653047103413395239326237081004982915847460094949197810381269789915956735]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 68804058477750078444539839723723019894860609946016816109495238961839071936167841695818478522497391502575426153467356450066470928771645132080982472394386859403346810506163989753551997300772957709729525374876430374351543595158885003517487055567432472409005770986844242568565058600297511749261335030093888129129770409611434215829530691214987688596977598601354842590375117739566924802139070319314015536018573085680161154646078542328004768957866938904913925022039212092630264105932834499270866863093075839503273531960127912948619454404901061708005599717251550473610023134730020794427903377575528425959399687382424582372567125507668416443536824306017226801929809099884158797502457147725653685067998430568377297815680838970381187791045695902349751827360253887524273309422521716516228433052221453487449358915541180246603152432534031252047906790135481799243616985554466684055191714311107434920017873129415286571977012472973224742375319402102320748916653110711613037459862060315407794175746750515558745263690410647730407229969292596883907754516294902864216548416233242718847459256453477951307792699958838334062615773525590449702219148168535755774767864910020054106302394939241390489836042936687765167492999042984972080063909437897298344778071288711765542941362135595849573462037887063839565086783842651224271177535195511642954438291104942240448351021011513333250558346122306083666896255268037566969284044144755755808143468244170263889179810263685778676189867538517541403846130168599675862786261214713030075861637932152957230571698766852459626166764849673825127278089626940022637256928392470334162833017050770932487043262767229772958480202562255510812287838868482083305080346636240451434956039396368184909556549878799361669276353475665855212970978500620594224075863634538122725261355324928081368264538781525463976365644914876355553940513238273370708676520931226340547624018468291441556953709532137164988675309567405821729167069158307203527222340228872965750865784662951838627189135816927691225032762451496289401032382794014696124381204240534164943065600691431849211834725609821805778811495884654634786436095704017428803373261992657841949711433335573533271159172759066087331988148038333641509618237321873774267762767322773949292473476954314988340329751108481007816666161942458436288734957747056387567596633088669501396696823059186895086043668279145288054769955697541977128017377454483273553199616225808827036866165402942872928149307693924591838634214245043871100404364251773019028406665561492471293968039912563986475519137817500929839771992043584378490058459723768206465847854482411963233842521380210986277912027786901060619547951156178273393508851664840460587110009747728666654926283909452903649682362032688355488862317418685761933308379031106703324999873493695004791307511296872269688852586497398960865343756510946721647438826479483183363301368377841378792396670181747014457665664871502841757657440852223669207284911809)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28383162633512583487022903833996664127474926204111741940404341284535584334,264782796915679820830590544,422939871072418847295054730583800428923726659668422254297296979539,422943688629297510069787412813717507461829603024886350583145219668,51628402311338362584300597944296223431458547270329205666399833,290413231804744997826248271437887448827764097725305913213386153950325343831649,842214296632820577117413834587308998460105289690219172552173942844402480771611073386521052581438160160360,4327494379948750105891350976197232529462392009623519887616196142745212,380881433777830706733938618398115226047565943616509550044982061801262684620537,380893470423459509477183904612339037179955018350557015199134265243508990592762,42297366336556400144597225012386554463076007942736847819796929304465819388,769323143817780596318879095395249029129232146288822175,51628402254468411006290429269905659302788657759909142662006690,5284768308103480403746464045665599842790540002618164672784798883563428,769326433668504348031706205889938470891681083706099621,93911516671890347706889740218447447828584849524646,769328260991636716296278224290040965960718859426383783,51628721121309120405861925497374992832764353352045498882901928,769323143817780602301216372811519475492373601935738793,769327529973176419422234988893756652241138681826822058,769323143817780602301784389223982063247787550204807083,769327529794661567476575303453162626185573623951312812,769327530240785361804602466592185271512919019898587053,769331914656516173723709770905149055590236736651052974,769326068560763869317914463599675317367564666896959407,93912765600725110641257999077171309733402836780976,11463971533655505952606270168462451211773462449,769328260991604027256061637772542604685989220462151602,769326068471539094501573081552880313456410864343369651,11463938866548281542513777684500137762025162676,93911516671881706994601826430324736501136382805941,769328261080807008050184150145726106342667064872060854,769323143817780602301784389223982063842366060747868087,769323144397670766165759151598497020487110021292017592,6302295200367042115132106418703347646316544844524520228793,51629088923229525632278740548932210882762475824233010303027130,6302325139229554720531255739839007246296994883948510496699,769323143817780596318797926133084267515644552418740156,6302295194155258688607046655336952132248100635267659253693,23131806259862875749717778587218696592206384198913285811868715860024080059796215351230,769325337720720423067857752704448552848169570525300671,11463971533655505952606270168462451211773462464,22888972644716156827186714741879163447354586223617081594270176365450863484668789180353,422939871464764649636335610033196949402316056653304939014794823618,28383176108548599112172462261686533958908400978485622184615789612986845123,51628917268765364451124587666033473381227838200265469626468292,28383351343265422556912600177876685530645038143069994631447633437006284741,11463960644619764482575439340475013395190695878,51628647528583833290641562065483466603820118471150272504973255,769327529794732346208894858653563008103919431739295688,6302295194155437132680260076636454493604825987387955136457,51628721118313772800065124357514711817714735829637909982791626,769327529973176436702929249409497949421790532658841547,28383162633512583487085768500272435487582302757501289386414229557456717772,51628402230519879132467441120939075048413435906350694456936397,11463971533655505952606270168462451211773462478,51628573980782551867707159590510376055383635696739292569454543,6302319152918848332940936645934847426657882534817637386192,769326068471539103141555054154833487331156756165609425,194974266319607949749718769832769711335877266468379697991738733070075298879934176479299538,1267796896192209237516976703443,2436495720228541362678090483669,51629064367370948589321908470861152352586718978211133294692311,85080734004738746006905368801891895257,3464754697251205202491699422450282790920506013115941865093536937199580,51628500409011910076108186180800364236910431388703564651350002,3464723423825377841585707453946820157689969745631391110648234778085365,232515972546190623748943149374761697805698304403574017892030109805374875158527]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 153816785666525510205612678978878152689543026957918379835700810829066569525378466424734015920016420079304650326183972073657183466443414493628349825626450415103727672656044475717460337583379830925210179241966100683309725329875385530773577787431618449592673460110851806286605605864829479001548706427739104709293470514961497814176885349155844650866126029802774753618434610914167988501551829340487909405384695690234746847643342670955372816854154864937468975271245872940059890360762770296099352679909840638437230985715938598636667292218400793490562079923190847126982027033372482181378134173212587622033240459201756710049302050118400398693058024087431496874362157865132837383020729344923455460916518440725777348976197268709719047863705634440338452150082523289746761208102082309585743505972044877935833488160509550611587798283709635270388337782641360108284027123265097154560803913048912054155214326177349376068146001038546005915965781831500493059746588429313807036278750485831790190658352926221152476883293554569326643367722319128482833201042550721491126300206587650600137704820148039321669628599968173658062141959946705219586864827905545248310745062129696926599470205972651485250126644357565301936976929966907082053605513832798421596029193338948957409581391887380158990892549743249868572701291013601071193552600307981868770084695495250543085946249817789966046038738242082471467175711459442627356462399198556280724540167070775573169657412000642643828931265580539278313433652000044452541694746277489548850549771054955125126227645568419496405326090180689921373411421011544143193901934106227184527242397931824116386545644463532986880625707091180681783076876534830191014342902798755872392071130007034308092402797547827170026130500929130225999374950888564846703633304473633608309047984685459021458085300739215587279155152821407254340669888747612525231779248069800541006811624486232951708425890743583331024374708551536781444100592497785674439503318031459690616909245459599042685489063703755294355396821606791324492549022481930603544380101655433457722750255578152273007326859507250920896170265741685069944319906837757184496924355319456160591431499281291790250440815786263352725539383196687146783750821686519964610944175414357129660807146686252828985657398629608840925194801670549809253605976797327779779670207971454288560927419523474745555570936720466459102410043287614260420557049606129958010489721268159844026208402926875698667112972697366583902200158623677028358385203650973568000508002954421037334622636460266251522420112534780405264347537865864244665343131279956409220048427898343503684195704060455387745320199262543896107457226079432782161257241168393970720493592718329929425248764490765039283301416888204170652479113032002620304591846868147431355620996246535132903895875324316537426961075617499522684204296649463913007264854993281410850356486213357773782593268036442226497177373387468582384668815732303383421871758353007190031128652441816909893006891214238413596540284153168092381528473375379959330723231736040151981438343033)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [28383270479881873018812004227411181064678455236246308921854149890007156792,297422760919493896913406015,1904751845761871141138625336846224546498777262669137003165144681932148981365721178,190000548288287026895897217485824797055145679161720311893427710309192693964284333107693818,3464723423825255197041088352937048596603065999029120649208901149444384,93911516579320915508119209620667537280007803291999,51628402290386274933037137706076520525811898209634812731640160,2931567749578026538715784071522,190101509330620783361684669043871074659,1339502943121999288230386997679191204743524,310727586555662517706836325,10385851542738455350479259406715240,232513653047103410783523600689235814869864813274638016448442526702275295365481,3109858921414632362676747094378,2912674044589141195103171983595228157200664936478352215898835829630794074270812524,931097635250062623211865052647607013362029,5890280121784078678767401599517631713490217362011895772984284564952774559795967449846123240108010045956966780,769333010425730773647455987427341259205560926836050301,10385831779219303918521697246169470,149212574650056473895002882062805647222848684658575238006579169458894418572222036899121536,51628402230519879177068928194686903330197377913977534065985922,526613087456193161746066391429627959607036013833316759654699944364,51628524928943487201251637057691210129485010761561986773076398,17971592031174085593354883603329431492422893524184508697354643433071798541541704878518,769323143817802384360951316640391337934084364211374519,422939871660986938418323207294809000307720453583339436719511751096,769333741176549439098915079361397615288929288927365583,463012206296972344693768010352560600413413727785467641164171086200823354248133888557967360694327322586952125287549395,1047162826995377337023618047869424072435766099126485767884293531672002725331368161060322265599]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1136973190774798413348375388064232577207771597387534235817153714125468258210051926204190570093245602456599285821594828027231071407656610337107766845818170466451008819148357736896738562373961751791818124065676743096613651737328445903841735418174039364044689682045363748268748460099307365800943210354701081908329010635908279003751295147223443432277937137188311538050053419764659952883676758697681791737016963720283614707412177584903693649780584889822707239852728821977380758218684132548975791362789828982555561710642016374250030442174812088745161794903402178649344747033100604610606092087453558279094555850244967774123064827521340932169538040280059442972018084331679754613064182993873985797445527648459611616378842557110764973544987783918181439234402351506534486122405450278166581778453269386494765215798483392432561213191485241297956406661912016687902778715773806834541272750717283387277097550806192834432794593403468087832285445054326245560221540544792033483463694190128045273205092544970455878943939527567428065930258935147407886929990402807095142931663005509133411552041223879196586130611928055941959402513494658959670431903501872376137767161410046178142548970925366259129024451435640712296019313152490836352140140259459407721493957367912687779800430159619854690651543475806254177204680094323028824009888137454212313976932115653159159400513715953742153907017177169543819987063146320824561029939774960908080112491383267175147418246555340140374084861474462213184822756136733369521439880070500253859302720295080295058185809335969971532099527753466196000950618445907989154268821361561867983137583315172635760361059280312190555677887172024835463472641492388483901095241876733046871676064448010038074074593219829243368851521025733256756833139715358167179635278524126153943049350201775705680456677693133925825035742616124867514488787515681911440681057613135068129985718804577959371730336435679225952877686143942625158393488069159341411778369648868373601450113828920012349747415930690679573735425433857754763229644308554740810432911457267376766936739836343347234368379205307473644620498654506433338833620018993157030917259542079766845356835317610635937172533072688731725785584720897005714092409935573555091360129897278658406684093545077067759529648216261166151834501686698374006148111960620887910003518180723720101373482343548262300248506030843098425267738171354830359312532286304334885881546787196841032531211649959847515681667997471935517641784943662694402580884471229631144696019618818976162133506644487405314411896881237980319158594914617995719297262680928182195927728218224486694993406123710400185723678141133279126910044700986553922559408452659540833206624915149340729682217407148276309144458425878489248379031567833385632648019414981425344847550541073695443067117759223138582112571679655347493041926196207780956348553993703126903922566093569299524066279123599025553990)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [769333741176549439098915079361399238854633543756466967,769333741176549439098915079361397615288850123284859877,769333741176549439098915079361397615288850118453021678,35450833960540160867461947197007745214244507842343824357075705274456919024,1904778084545628714011158871757986270956618005095732619624082661750224750908034037,28383405261506622823190021300517306767781475679591942558448254508503419896,15603756793110729174170773397518455334819834104181094823120656622922806668453412654079]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 780522679045479104274227974101549109321297506304448011575280142012948629162589436785601407204593769654970956574247615047510167708293580659958866157773586876689705217559777188648677882000995732409867519576785904795254741275789395876649245996528507692624914352877578230838854840155045570162684657411555918427631676596478603507094400746003864703299464878083108004546466131050448003272091904921103028115754478715291770848747812023237912309608179616280956825766562520794323794007966235451477423626190942346041939416035273160778207729759079681497618930700480740076054664075245063543109694476466967510706129852203820827508256997451255656597714578220130039230481615658771906452546831076926638934957244128829385429321218224817705941790902849253525491843537260973326764294205524461388765753008737787019234163617447355532095274201912568766303967614350162446854188112405123210414674315484151948778843896734282066167934185315026733652270987969788454107339424798554649671286702346069208037115800204576293862770666293789733317985197853171663657418280282043473335971946273542834975959589423963388333983378820656468343572134769256874259674192319489226043506935894158025580504138712574698660786981189858943320079429554438645860801146539660640893383990187223845852631737085604962072935695790838438420304785633925332704327682148641220157029330859009258206813329773944351726370087481984571078706508508472417715056783699743108260209458515474859048650574598276782141966230993363335690237748550359976092334061934622737050688078677086760014595776229671477348258961532764162497954169939502385969714423369345999681804890106386427107473972748815579979996184522326010981865671973493084466665044261215819870470182703188273673688568164119551689720636391639734191783880959666989261855666596779396712226110489334420379453218688918216786126401278754255846240168515265090316846723182595670754845008412294641790734937642866674221500786670982305839245098296435550257701520528672162812261413798739609638474281048263721410992470508060007085277373184441396651953090571219203274600424622033815850080219573529872661801995748258998461078901639589589342454759249327885804256088395306728983859922619014212033563886773818204905072645209726119539542733527094920179812930759424175594120717644640300174660346711104852962302261194161197469838232409130277946549629543905403138173808273408003141041691616543643422917977770755201014545474123816758098104054020959434023579562634154854509845506836681216137653355022322315573148542418032803334778037171379618918299995090592816346849804128869615231520106873574282075318217813287980817143221582670708182805280075737371942644539637712032886833647009593143436526530720477036017736131888349185280737143760713468120446983673253178789098398599317518454251547529169683352701)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [93912810202215507702504282148608107335064711646301,51628917247801948868799377459549806682286063968515350963997790,46773449806560135522693736198310859043419420249185,3723878399419406489255348456546,51628524940925244248466672917527999803169561864496073242102884,6302310173452788566423571689461768303960618283257564548197,11463808176186391656380860896559212340081642598,93911516579318920449072012462546185472565195033703,696972068289363150149536958678749095808125,1230497555438600578492937392612141575561028851205927420049123843189439554196979224556444208257,3464723423825426893421117474143087233735775707596075620476915005705352,6302382016123399317944738069976293301852803109468339752344,769331548924093442744537773834147655420605098911649177,3464723423825255197041088352937048596603065999029120649222099047861668,51628573968797871683374873790835005610656019860127877095017913,232516193334612962273277388328699282397081860443800128262387376930455953919487]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 34281683400653722223971545963642355077483687204442397673888999264433623844420606388490591768615941917026525881014652803852554130647356997952598896976272329185307892417211545512923397138948930228828730977170464795812068944401758616262326632330067570228963049960024057246905957572412617589854245699948418356676554247730046582737450914298369988363302873722417471611803166406219739169811328158062752879768701888000136697517217917422850475131722657729568263642244685672562127112697884148998415557118597214713959273974713891642328199339663484917683037196776050026899316449309983186934738182142190317056856913551729218210299685648585792602600982110616281030969273311082148140472700409078054540240990549736667694856703525117056238089684837582434374168238068763113736352459963307978825594324114072995031298271313022325364883838610690919546465093204185278339904478343632305202096142432694683876670726118912971812258105513871091304114748845501068823813872778101214183543777222776313064354773875951515376383365560017730891087603466451580653420653967552338197912280158492254676612281512719511134326434486901555837411184906142458770914902361914693137358821899259713280168298774187942646213351755596929472226794119976134445747560635170806617894748331031669000847656267328049529236908651560819224054919230959527013547586390235032326767910161173722085331417625901770598334903086856341841943720568136133310979847678563443041041257254917190053236824125124229976600203392830950806411287051063522516853074843195422155842952592762463079071351938311441478855012972252351882862738549762876927278269384927727408637700896642721970189589979168658581037061841968210622092568312149307563313232464602757426239503402473607547159161963357368567907242377421599464951573011409206353537410664781637663377379217462073470828726491444678464863487183364170112307212841497386140137210526530091464773260776049144905706897582773443405241677378065628012683397312264643531980934650697795447266606600682412022253393157274676335832981570738899081579054769439790210411744436689319225458157517635255599260800404396509980340381109919331155457008694265857541981084615409599212790710142862162055932425345120011589632357389503533182440322987744136309958484671276843339711798279308337754949219236766656736471104591326823382451451671001399879124652155327942718098040615017151031473001186530219331738564055605746759328833980984717405700433990684788276500262904768294150253355675994679985553794523368446516583361085273627100724942104646584432140632274606215683805667109558474753686246970619251522086272552518304949802827758341488494368736410867062964574049252954423118085174262968053475746955427142670986980643427234955654479884488325864098594549357715275462981127083560105930003074739672293600438117227859930173581364172296731443846684528982302428)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [769331548924093442744537773834148393290368047293714174,6302364048786173482963253443249327914862974209543331893122,528258591866394795864917542573116610593736770648377747470562938804,51628402230521340990916690547805835171714411553972687492566991,114022994261055455840499626435167911995821858000008776571593003556667351723614878901814522224389017599]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 5009604638149613569567513962874194461450629462774928716900604399383641898898067488823762714195568576545341817048839029961153301973302515718624113435392814272537321607447344304148881729370782624144617478230543541741852027655782257800047213762979656876165581869134494716544809755828765074427986267544962902827012648785166622517315917838088183303316604430218695988140504059536900044993383858834321566007942109419051469327794327341423233961789841679829862726065986751818083184678396959846707124442315786168145872541079957675628769801173651150798029867477718496229502130623924185868633073103698998156467647906470889534475228442644851292588399419877979724161201819523826717297038455159946299329532912518474970338049207570609088900105527314876694600067226742246534694881697950581112399485983896848699682427345037086141305411665480808407988264653014047520083774386274714166760359273733099994047807660290999285791123152545386383661869094681704625753429026235247187708370729264270027232129730568229143382053629845104863212978887784309824885624478289358770417166666633656428045521858878560453310447071901020549781529576786263962445625682000798158266225548866376558486250226201811921978238187889759613642304258460783755295344229165225383012127614045951128844199116220963242157851743798057171174480869129221334279884003992608012355583078592632842150732413975252658531970698512275055204750101668246341045630915171246706407180002772562480447882828350992621689107713569225391743029364537217344777216963385873612672392611977148745874902383499306155884107972792581541696251427051091709612495564361853006913608631675899471091990666312455534131684587916178996597766180040378917248875387373241657984043842790581951966717815467767510740525617687313472162929235539377780945589529918772451554573144528849073184989672624266624803146793835619505728452258674265647282935399889060972317568597875996159936664503478346101917503077788896612526895830886703101272096634538732862898138072474720731156073888735755420127737359876501409917334363457416925010247109578181479177991674345665472690268769443916925647541033171040824912731573604153838528610178464697423394761332242546573111798581761435931563386494957081706463146846585604071045554617631503871383516307924905653622887126652835428786766683365930749382822717493849567687680469079663067545961697264822812536043017141180107236624361924547838612968972983717932359093881027071401709418031322265703651338554046951555730781204857396533464510522939028800411776987246715265264730225680389140358528612703020423849158825687003985387587214466073626823372857573293386697431778589668225446175231239733255717392794044125657176081353593102555772392112087080991806918614519228765741209227313390339155799460432708316432175448105550184)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [51628623008655179391818336605155012300397640736235441538519451,11463808176186391656380860896306907403634659740,10714357125442036119725165189297749572826578730395961998488980728650750935672128660173137971663276,769323143817780604295058366488889595499269452593418669,93911516579318921422736617003038352758188453188015,6302364048786173482963253443249337593205596954890905538997,769323143817780604959672364381351073726035132820017595,93911516579318921503866255417644818177835614392773,310727586555655921979642311,6302295194155437132688236255927360012422150572978256269818,284125167235565536257331707,2223440627009464142235043887569128628587355516542100950574022156061691701196116479]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1133965903841868510129298135805070826324520452299013460100607464290604596663856016347661850581269081123988748721003689126489844789769942194823597684786155825795003114486941620648738156384428131143810241812049031352153705563632578896274893453208498888743405752503645700654440524623237877533500454392082503160868900361028158939537131251819201639418430014174205398336092531280296375280887619378953813630764971663766706097692686676514288516943432766540864540160360501365014383229169901552802038316689007900043063624006539898862403917140045859669666689602972742921711738786742787954767720296444289183366754621852050694389981850080210265661043678470838898130457038165578894823601069786467342714007190842436276713210955493617694978877883833474390147853000790250814864304774331619509619260914887747914534513615308672378869717865363835947090373274629082211073898939217657432881320542331466379393790667700497384592956446429879545324395580666024391937232590561366146260677602334625631624839480455683768004425087817420940696023660149058300847116786772444065256074498447147690737187858706302946441426115782428752128739692089047744080079922423183717696706262282614210334976017767692802505665131291933719562522279785274347797053337547908228552700575504205507221275843257263390380553456922649776941311555710674319017612818947850011956765959313100262683087947497954064162365838515260675855125526642651276369565921670933567922661480669626407939834261987993153402140471537284356141658270712515364631357290980890299434546370666350938368740306983897354030964074911722224717162151089029629033044051619816666394874357941840560826644958830577983827084802894814484858868718836602562127538901168416558707420824779389296243908874726815465894684491499966692174301280019096984297609676781000302054345759561164494339755320132458603919728604804566318335918304238521742421019450148434697185777776618661696888924432471761037626193393438577786224310807726613459472004638442181856507292221142395074607296190238930606418534453165884317270702163987019752577076194123402314609262851686649169095049557676031195048363276099896705920548048628114861710816693096286960685138203311448643443240641974395500674682613940866006833559710078687341837716318883204847487482266773351058147817799232529145909219475459628355277467122794878437118936425990855292646290601807905908164707382784699554105948556183992313601863214294778089987926600067398135871679410754685401890847584389549343802748143799792519464395796548424256362238635271138500224480599397125783677677233042895897487435552079124048319713139606301161842915952951344619106087112407914809642197774981148998759173332925984792023787500763160280407136359873971142462147280170965701177601058169349478353404300158086692113757633837111904520430688768696861331720341963000705662038038292012777373434669)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [769333010425730773647455977518980962143653658939937293,526613086745016453368410335529019129291469246017630608421160997542,28383068262173283440210546894859021840448479527836217559412272662972781252,6302382007718293048666420457549380318514849259442670981829,6302382007719675841889321788226437985734919809117617181382,93911516579318920935958786515398604857026102481607,6302295201463168326786759892716991943543691700411468927689,11463808176186391656380860896306907400413074122,769323143817780600971988377026598731801441161469809589,769323143817780604295626382901355872603498144651858871,6302310171989814922012564755780743166405950354740735169465,6302307178834461662877541743919817894315831522297482892224,51628402230520244864759482402267167466490001999926264690168782,769323143817780600971988377026603897736471725034755036,299834855084662207178888157,1904776276840225562625285424382580284526599596414445436694344491276978534751392767]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 401805408280729226719213698077414697295755865480000943352553610447590250362458570598540371200340761624312557801254464388095946435293832779027739481063835221198690242587410543943319864978062383681791580326349934530469676616065893601051332653818093053481670210524002342546710867769345570385480162500550709596411449675423239350868069242244353027738603134734869776907846662589125369104247586590620394153213166263506884033389542222058083638481033684056970173893866309552618690021305203387044002281946619356150710195325893363958329484894423548264475807351350696458469288316579665424824387159158565988361885926372859857038626728333119974891299657689671180352717552190592986122984001306737605847423454549570075285539206335017414720525977519979963263678716995097691534557913555480841134431872935768333485498330954709550493300807512267493128607777307155485822964600195510178620622411723976201858007052555522040943166458931987427364163119805508835870460315994413097658239976889567827156793163382774856402401675588677065188007191249544820466805422545347773603652136076045023848770117954861600518602500889497191292100512937405922231975262242824112647091621648525099016861679338074299984891049786766927768540559168398793332494854937977555578688252964331707806413818117274692287422143575429291639095925283741550546271575879135665699596849166474966492301567221083639932660435338986292824416561050925818978502895816745145252472207936018198804432834803449074339005522454759582793202892917269420417507080820987143002063215600451836410227253890898642234178468159879168354967636218378025636222263077920556570011937573435059305429546640585746448817964092806590583188342050298951363311013965639265987156931358402403944643242026314767714178231826888234121017358441182181253260303943330460042523524935886318604237173430679216836808058785499816919204672523226616999905986672515840491232271245995445772716041291503665018782190730034435033328691586707267836526771144667109736747884433034194379172844043261661063479861795178300408652229566425697587518094865125610126465934613557995455898991743785977060082155823918877993319512142791492826722918598110660026041127269905350842429346833904156732266699129793596693883425171026103411646838416784615744895796571428585513102412978435457824037406564105471400752356186525380512786255225164833795215089037781829037461557937821703156205747054488633228813628432861092133536523766209741133108786457435171184447466254720393128937833354858865200382381413431983061398826528614540962367330923620590702441357478921173153706921290187919630387455754966843963560759955043554158765388123505091933514744794588638041102753150016902341852066768214450610028424722561203526317216497421477216843097223003225370837311147118440557260648920260747729318730928973906284791871982516558609787521910013035742970942186696897694569533385143718712002074080004074)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [31436639010990706185309,769331548924202339084695508694360493919951822884492382,272038565460624654140494943,6302295197078663452916312166736530676609691328635443926112,422939871072418847295054730583135815015022704959537376864960304226,6302295205483457636993073348434587955505870816502934197348,93911516579318920449072012464760641442544239301926,64283824065553766280323527286257217931087554481540344018687277,232513653047103410783523600689236394836276521321916138081682700431170529973550,11463808176186391656380860896306907405245273391,93911516579318920449072012464760641442539139028429,769323143817780604959672443614350767747050838445839836,3464767859077143026431795718566704189225116331339810658908119271527906,28383378339413792742025023643355476740988424704425796551055152899203323367,232516414325351748499573460068832004701588372450844816497978964690331501909486,3464723423825255197041088352937048595872701207070629115173745041135090,284125314881619706343052787,4715993154919165140422666579918361729614874060670471672750817662842572188610911732920824725934019758102205951]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 65135865524543822746428772898889322140075519294034976246447669013679913827877144664194741723637932295046456165698323139029692536510259642446674510944141325585796488945179850185771615461547552936470270249689419401697870250636593053360666535678640410738900463456196264036020060075794252441945642396006649701460234183353607888791973503081271033921906296833922376733342387091039740879616101540771650128625267253997865190477273241033108774190147114535615977818828130136339069029809946727624943902710810178501084917639039533720352944795709811603821831826624944195962073991905066219822261490419744568978636876639976239755341266924794782012760542005353920560370599698915790655681052535770234823532876863755426515999149854936666278679351855102784744027900974098845063046792189451887582712881670268193221619305005851492745484667282549115074047529482708264735793094345317150553623400264006354028455093552768275851064481532047439156554839051451218056090769685533780470951235530621046254482475476131033069149926305250781506254526968169390004357646256632132277497917518051193534958279772256285631327432124303522630366667433655300521672691290251747999000154146448322757964601419072835158243872880562125248532919662887644884881385301863472322626459896021490298813043636400915388222622712270508986775707019726870213774762671095553440527455544047941886796533424924683127443962438189945919931739527374669264953314316759493119695170426121920119695538204580404822296411757619473160554906348709892014813634012734317204685642265251367877270180042585184801936936107734978717300477360751718005350750605195037717622158125261214889476411466505261729851336284644761254745815799495069192149380310433764331241884178244266339764262158507171390742616231158375463362469820991194452976458911922994999348653824231471371147294570942882069369866408443991776607412498981888215679557293380778034845542922810123127464140039738461920078813616689102820394962745732757752926219383597692608230782612211773580562589608151690364797858814131504038162606122033517606757384501597588223562485091604939074580330243143471588570124071657951129332729348957602575846484567844436474358394565528642567514576327503683052312449792225203989587252938566581824714408981684582219016068819669352895310536559282237838044425838380440417671111600448689586850056343511650764741613249271057654251728016871982258724157072393550088128901417396144635776608933565968377653778354895929926389975726207152296238471476923357403481421659795256762541036149746676343374868530454152930334618236992486993229157218281803029089691214369672363283853959979457279410790116114015867424678274820176259800986602149540464587489806863864498901760206395970147927074878544233803898926412561435498564137125376177809950187351347034404436329030683093126668366376517859652980839693588343755381038694992441126504100607002278339083446902781295595012424987176166957362143818001167985601225528544074838811930157060804309)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1399390646507127887741804308631214282299004]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 125 s35 22016 (Replay.Compact.unpack 125 22016 3608477429993731216173914811073254596491062135691722663201804367567140447536406361858502816854801730202904697029130401271905496480085827782068277866382480617678880888512313713057112739699798098188763376210259529236567788983867602624914283171334582749381606572774667205218279205677653575962732510361087720075727183434895037631689632952543945872882458142275503914382414699942874235216662409707551439661891224389720249191950457936765886131157249503287965262052979666587075362410671619629372231303256844749483452666351057209028111000432140035187529115098394590849241080370380227451466070257491468086635785300908002654914204496018798069330813573436106775637451209588228200)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611680761978598201049674244388415645724726784539230208 := by
  have h := step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))) 22140
  rw [show get s36 22140 = 231584178528552284187732611680761978598201049674244388415645724726784539230208 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have bit8 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284187732611680761978598201049674244388415645724726784539230208 : Nat).testBit i → i=41 ∨ i=65 ∨ i=112 ∨ i=153 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611680761978598201049674244388415645724726784539230208 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611680761978598201049674244388415645724726784539230208 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611680761978598201049674244388415645724726784539230208 : Nat).testBit i.val → i.val=41 ∨ i.val=65 ∨ i.val=112 ∨ i.val=153 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
