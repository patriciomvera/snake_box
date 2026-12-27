import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275109379) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 79791760605864921497911300) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 1138699))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (.fork (leaf 6346382602072256233604) (leaf 7527046286980775231620)) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 88520417992841))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 46731190509587)))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46731190509573) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117110136316053))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (leaf 30238247673875))) (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 47832447049751) (leaf 87421443301523)))) (.fork (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 6715326495144419672198) (leaf 7896026205551489900678))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 119307280490633)) (.fork (leaf 119307817394313) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 50029859676187) (leaf 85232590957989897410068490))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (.fork (leaf 51131384569883) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 105014166282395))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 122608365592727) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 53328528793617))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784))))) (.fork (.fork (.fork (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357404707) (leaf 55528357404677))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 8412490009117514285188) (leaf 30239724199971)) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 127004935774371)) (.fork (leaf 127005338443943) (leaf 8486322024707295297670))) (.fork (.fork (leaf 97318121824421) (leaf 101716168335525)) (.fork (leaf 128104447402149) (leaf 128104447402121)))) (.fork (.fork (.fork (leaf 101716705222821) (leaf 128104984289445)) (.fork (leaf 128104447385737) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 58827026571307) (leaf 58826892337187))) (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 1417261))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304007577771)) (.fork (leaf 130303739125925) (leaf 130303739125901))) (.fork (.fork (leaf 130304007577765) (leaf 130304812916909)) (.fork (leaf 130303739076749) (leaf 1433647)))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))) (.fork (.fork (leaf 105015240155307) (leaf 131403519221931)) (.fork (leaf 105015240155303) (leaf 131403519221927))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131404458762415) (.fork (leaf 131403384971431) (leaf 131404458746027))) (.fork (.fork (leaf 131403384971407) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 35737416622097))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (.fork (leaf 132503030849681) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 8855301943827497320592))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 133603213615283) (leaf 133602810945699))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 101716973740197))) (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 103915996881045) (leaf 6936804533563976614036)))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (leaf 35737953558553))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 1531963) (leaf 105016045559963)) (.fork (leaf 103916399583387) (leaf 138001394393243))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738221912093) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (leaf 1564735))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (.fork (leaf 9371810785588483047582) (leaf 35738222010417)) (.fork (leaf 35738222010401) (leaf 70922862567481))) (.fork (.fork (leaf 35738221944865) (leaf 70922862567473)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))) (.fork (.fork (.fork (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 48933703852103) (leaf 44535120453641)))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 128107668906183))))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779)))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 42336231399437)) (.fork (leaf 59928551710733) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855446076609906933904) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 63228026216531)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (.fork (leaf 119311307530389) (leaf 121510330785989)) (.fork (leaf 117112149942421) (leaf 119311307415701))) (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 103972048106303450790821912) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245066955))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 53332555767837)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 51132995575837)) (.fork (leaf 123709890978005) (leaf 139103053766869))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 53332690034775)) (.fork (leaf 69825498701915) (leaf 53332690034719)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (leaf 123710025195679))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690018385) (leaf 53332555800657))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345474265) (leaf 141302345474257))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (leaf 8302034753247350751392)))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606166782115))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 125909316706469) (leaf 134706081079461))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 62129454227529)) (.fork (leaf 108807751456828358694338600) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 136904835915945) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 8855486620552901755048))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707)))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 59930565189677)) (.fork (leaf 62129722662989) (leaf 62129722662957))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))))) (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324327)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 132507192058031) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (leaf 141303419347153))))) (.fork (.fork (.fork (.fork (leaf 141303419347121) (leaf 141303419314385)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 141303956300009) (leaf 141303956299993)))) (.fork (.fork (.fork (leaf 141303956299961) (leaf 136905775456441)) (.fork (leaf 136905775325369) (leaf 141303956185305))) (.fork (.fork (leaf 141303956185273) (leaf 141303956054201)) (.fork (leaf 9187586568371679461560) (leaf 2056315))))) (.fork (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 141304224768237)) (.fork (leaf 141304224719069) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985967)) (.fork (leaf 141304358985919) (leaf 141304358953199)))) (.fork (.fork (.fork (leaf 141304358953151) (leaf 141304358887615)) (.fork (leaf 141304358756543) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 141304359002361)) (.fork (leaf 141304358969585) (leaf 141304358969569))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141303956250849)))) (.fork (.fork (.fork (leaf 9482770506746634698944) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (leaf 3350935))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178761))) (.fork (.fork (leaf 3326223) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3244315)))) (.fork (.fork (.fork (leaf 3277083) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3440927) (leaf 3490079))))) (.fork (.fork (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3326247) (leaf 3391789))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3359031) (leaf 3424567)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3244369))) (.fork (.fork (leaf 3260753) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3539285))))) (.fork (.fork (.fork (.fork (leaf 3424599) (leaf 3490135)) (.fork (leaf 3277145) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))) (.fork (.fork (leaf 3391845) (leaf 3539301)) (.fork (leaf 3359079) (leaf 3539303))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178857) (leaf 3457387)) (.fork (leaf 3539307) (leaf 3285391))) (.fork (.fork (leaf 3375473) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3416479) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3473791))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9664782352) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11543830572) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16107044871)))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 92369580261406)) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (.fork (leaf 100066161770526) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 100066832859176)))) (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 138549740404776) (leaf 139649252048936))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 138550008840236)))) (.fork (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 139649654702126))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 139650191573046)))) (.fork (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [24, 27, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [29, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 27, 23] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 15] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 52 (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 39 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 42 2 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 0 (by decide)),(m.bitC 50 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,151735020720143,81369497767952,310099059052561,327691245096978,362875617185811,433244361363476,362876690927637,362878838411286,433247582588951,59379265671195,332092513292316,340888606314525,464033908625439,340889143185440,464034445496353,393666775060514,464035519238179,85771840229412,94567933251621,94568470122534,367281180872743,376077273894952,499222576205865,376077810765866,499224186818603,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,178140481753146,230917039886395,195734815412284,178140479787069,230921334984766,459649822396479,477242008440896,477244156055619,512428528144452,512430675628101,477242006474822,512426378563655,398961164933269543421546569,55572861002,58794086475,63089053772,55033827405,63089119310,63089512527,63086891088,34536232497912903700562,178141553659987,169343313154132,239714204815445,459650896138326,486040249208919,459650894303320,486039175204953,521223547293786,450852653797467,521227842523228,521223545458781,21745864799,25503961185,29798928483,21206896741,56109797479,59867893865,64162861163,55570829421,32174977212080062009454,208931102888047,208930563919984,477245766996081,490440443531378,543217001664627,477245765030004,490439906529397,472846644777078,490439904563319,543216462696568,208932176760953,204533591281786,208931637792891,490441517404284,486042931925117,490440980271230,490440978436223,481642737930368,34536448719079703908481,244119770468482,244119231500419,512434434576516,525629111111813,512434432610439,525628574109832,543222907768969,525628572143754,525630184984715,521231601340556,552018464051341,521231599505550,525629647851663,552019000922256,525629646016657,516831405510802,552017925083283,33021399189,31409672342,33021464727,31947067544,31946543257,31945494682,33020809371,33020285084,33019236509,26577834142,66311590047,67385331872,65774129313,65773605026,65772556451,67385397412,66311000229,66310475942,66309427367,67384742056,67384217769,67383169194,60941766827,60940718252,56645750957,302267762492004626020765870,257312835670191,556419732115632,547622564827313,547622564303026,547622563254451,556418657849524,556418657325237,556418656276662,538822176313527,538822175264952,538817880297657,279307900653754,279307900129467,279307899080892,261711418069181,261707123101886,560817778692287,547623101763776,547623101239489,560817241297090,560817240772803,279308974526660,279308974002373,556420268658886,556420268134599,556420267086024,560818314645705,560818313597130,552017925607627,552013630640332,25962752060549764190518612958613710,25962752060549764190503218990452944,35421892403824187412691,2416744297419774144179768430804,295012731564574974149791958,25962752079892577304352679485509854,295005647204103767823323361,25962752021863695240977312612389095,311907879299243541086212329,23909610725211147210986,2416152812,4026765550,6174249199,10469216496,36780085490,38390698228,40538181878,44833149176,3490025722,4026896636,7248122110,11543089408,37853958402,38390829316,41612054790,45907022088,120959970414857,120959969890570,411265941475595,398071264547084,398071264022797,411265404080398,411265403556111,31289353326164871090448,33650680682787769553170,33650680691583862575379,394124871286943072905269524,33945864629959086248213,191337842970902,200133935993111,186939257491736,200134472864025,472847183614234,481643276636443,468448598135068,472846644646173,481642737668382,226526510551327,235322603573536,222127925072161,508035851194658,516831944216867,503637265715492,508035312226597,516831405248806,2525699939344351588937154498855,37635807919851809476907,257527913381994995692802351,2079954478262363281442927644989,2079965361398734984301899256126,276870726549865660946780482,302263925118842116449866116,170826325723134018864308419711896654270,110876398015,20203726429766389912307142815322565,295012141304800008190693830,114094936519,4209126706414113260082641113544,29856974723800339790458176694391241,461828554846805744978694603,2476177510334555939557612818892,494455678061052546466845134,23041778044314926414897535674814928,295012731600610359648588242,2476152119350389026210031047124,2139382855178826834701491671509,2476177510334592010144664064470,2436553755900015486631912182231,116241895896,696982703006230876627884922821027457634781,116243075550,301056917940763964056211936,3793203039553154290014651683297,36750364204313750999523,461828554846805749273661925,278084965896596592349352423,19797493857452180284986300823704044,33650536567599694778861,31288614639056880046575,110874038768,30550979072081988686323,113021522420,2466273990020326973536880857590,110337495543,3819501137640591865,466650384209916075448603130,113022505467,27747218134252147839485,2466236504464184582819367490047]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 16491723770184344858255457275776093703245372204592312282514430309743333622472073809910857318721844776665586078112512609833267097328839266359143585397211083073208046236163985241898275199093155622689419446581856813419785563548119019671433841708396240998049212904274278121984579115303609202433976301165182357621486944155374369810302601061563567594939297172310758051319894933623064915282522690625505041837342601342993092878899925376541490764957168183983507787508358103079220251370633109676117414437267832992234869836713417399462331698302407362971807364080193141745046743301603122525775127078041754018256151542959175816711021913194981374054639495162412004998899060932851746533242272558483154772661859187144273793117963907367716463887942021018538458956241727767361707994671440276207132504763517917802319837576410546641440391410174582404802989197488314715989203242934623958715539128271784837071315929651973246303042164258514735150208499088625190332754411217071816782087430338603105603535952325058571337943932761716890509933428362691738516832709715543321517352139262552200266280807654528395477928757410510478268574512838694743424283122903020418396607239641349047518179305208278571772895146206279515177576511498553267292131260935368065820080667204144437734005876089778137512006130833879207795675008955691537903961150762796631520946470460641938586930575699792233349695577480195686766432709409155433673710390326899312307291244635948799483534943212279225965248666918072432747236260025966770028596864747001888800150296953665120148624992229130988150393832407640843002223831597091865873533475387495581916484763833640083706344312914353450929347749731310830254695146395484354371781386738401192332245221695457071278162538025410381062698474946017173701094437901570127398242087650226330337932740701670273668441080513752152724559253669612750078443573450700871768818715185817583233700611124107103024342784740528327620837491618853289721535923825602403953906377080006190796233845567359023166040518356604885448013341665467772311204693022874361529591802314117665061157285676432585104499491768616906197242664057249159548482572430932352616388500166288595422149559699529196964491754417543894036718210680653575814314952532564984193561666437340271122448627983445649127300393101450190510193127571995263512430873156321244104390816014039823221389192687213312486379644302481426777055743796396377869802826919471758355405343873688273928112020018714346700877701166050515706497138920858861190095934461628817228309404460681958416829482385916540353578129193978104725376183474595945687190689999768726383639657663624068534568058192128671028630853122731292264736584723854250535415110411496701631183212271794550641552101202101807981745956187929449715292175999932755382943653282448491684503205074029221804210445622223259789488451122303390992063321124979542447455121051155535226688655269724055769381352596360976709966458404836001123541964647128040875000033406896620431492367823694205123901314112675618893361550550020125879727850037351533156105104860039401376214076490241566706750658891937955202877737386009593077748059490729936307218217488574599235707616152268081459863700720977594191356126265289820348841444682213898685482098380442377870120906269276860811707388598347975418667714865300794518867117784151941811390901177210982906341754917572414751161789927021575362889102632140533416231371941099994001866641278097054010759485823372195484329347278467099897318767919478819337675629374559392902902200978945277638057955541246475999986211104581556923819420649930645340281423294723393017421943494312054932365003253798473092440397881317766791857302889748826097992962638465580312542651602442618220020356611658409919376878923574963311217137888036397177491298277256392890788037834038691703653552741320596424516816819923421789733230082485480839598533714553664048237261966924328892186173597183022338230731918692826266477078086741439969667607842583809849779735316994348328421191586631991920349729563544123177458697567799499087357768462415785992183663081442098592022059435543232514)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [470287788290532664729211393,470277161668759962972721671,67797605706495997883648211980384342539,301058836672367999631790604,3070244840157428127491185906189,111948763662,301056475002715806500065808,37192671763905632932370,3783299521305122734857978090003,284130628156466261864092180,2357267556681259363553881133589,1733320387077744279796490441239,34536232493505190302233,297430878405763610013012506,1733320387077744297390018794011,302266581756288516842918428,307104350853677382243488286,307100217846256132972483104,25962752060549764298607202233389602,29856974740725743986936144111047204,308312391481982579375968805,301058836456188620449813038,70456386216624323759461067773664432690,23041728506159402222755218484400691,111946928692,86177124917,115170382390,94768239159,461828554846790351815905849,30992789678531565876414272769593914,479958604479581744309408325,70457359891139638563532955323616924232,110873776713,115168023114,29856974723800339231959038557590092,28558900509164714169720504127623758,3783299521304960605267365433936,2416735828444972180940004954705,114097164882,115168154195,227305210955793596409877088,276871759909884336914338402,3783299521305122734856098255460,3783299521305122776637540635239,3783299521305122741453168022120,3367345621852282965716307153513,102821302890,36749283285420354081391,301058541308290038167605873,31289353326164871647859,32027223089113253712500,22717170333585490824875045145940597,22717170344465971189690463112794742,25962752096817538850997489246409336,111947453049,3179160593728676871368181158523,374776154674522877107835517,127895220370994013727906730510039206600894300590720,257527470516024240295744129,2476177510334501825987165655683,113020539524,110873252485,3793203032468739777818263032464,302259497341767517918794385,109799772818,305892030166741407243735700,461828554846790343225610901,2416716485041508486718147039927,29856974723799011120428926998319802,37339633152170875228860,295005647150034184015811315,93912587096762201047699821271462539761756528349975,23041728506159402222755220095013656,3080149569840360739476367479577,25962752021863695313052503131984666,85080896313544063617944993504364598044,34831632655246777520926,232516304018752999729116286999043977724705440217971928962599672698648887464738,111949288227,297428516934256594264888101,301057360662648111433388838,3783299521305122770042350179111,99063206696,696973397761173752458366480077895551161130,29856974723800339718409370964759340,304682955638110932312691503,85080896283817780883480220993607144241,116241961778,11463938875852471845005448502607070960817541970,166172891318783489594643439000368780118,23909826915584906826584,302267467254038449236808538,33649779844097590301532,35420667275173707649886,26861378024972473799520,20284846164662158320711406885868387,4090286880789503892529685402469,23909718829193849738087,11285538356791257764309948971861605870817874796,166172485690399667443894345174160053103,37487062721259958670193,20284846158615905638880020959695732,220050178208687569570337653,33059484033738884518775,257528946796050265823351680,23909772878986988360583,32321614270791040504713,2297877871589778082503177016202,24339961183164980600127593654915982,696970071039894946381681397786508253991823,422945496753377312500839999491394441415569025504370418848929584052,37191554706249824998326,418008781993445875750630965924003978346375998159032328236791927771,37191554706249824998365,34240472037204135482335,102822351841,3793203037191682791817545257954,6228816235081540447522869097671209947298864466217170539497,270826244341085788651361258,307094019379952799304160236,232516304018751352818390031487736903791112008311885064097669680138348111893501,301058836672403184003355646,51026462645684311004715694083493711198245031480712757768492031]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 668479271267515075528338967751126984823049268105783974648966705506764263218192719427217512571136095330613426881187062600315870838851917273655715538991989291183115149545169505265438364305378229512456231131647452447171493221284796941047707478534484156738606161301107202219386787582692173989857453082686089775914473541181632066963866375482303860362307811652642641500935954938310649349520508325390357168714543714904067806961666125828694269084433374652966842786523173017578322767771626416279908099462998368835057054412824130913088775253693945759629897840019588978521848124306517147555788133863891959503506769552017467261742605178089621310036893354920984879275443665874288832575260084960281999403809301550058850548802218655702449096033159902234480167828956434790028180336362839593972082831534635545729193700957445757658949773904667794886783290432105922650007798959173726440473820715171798445185802833875750976935185158314934718080885146933077143993011891528762656331205739441427652760399619065121384481773853503952469788940188781062090323264898188425970188490882952758813909990786514061608031400159538059772547995643352178305765321550717523160182663315272974553086339496536302473331286508802366703150381019444629883134571507697350199292231434987174014203893490487588702416135393973133581004993324515838998827268522205337917870272013694183805424514048812712051956813296736999612721358714919624530756313424207152021644389607758984652964921636171552807343018803462892853296874089391536956072101525464361929980913264212548352121568711228403228715985884648469981895928196823807418825353725188465232384526683064707929047543598829763676709938536132265375569748197558666736664468402489919369791326002655806118014204416974392432615148026238845748176618345079752911544108947601564882461649668548864295668740853889375218139758021421320493502142765159531468296193574215756055086834815169500354478846041690983490778635218506806544773308224907086715080953949467162725675046683670895400726176947860901177227290053135969240157518523735035639514109473307368199978889642069138824454822586554108659140953548674668812298257809222779111338077323859185600611488680689694448493249077618822566744442094681697246413217540485422437595375868536285758582015630030778932382745851885383389793104371831968511658333635179575521070022162217781326827674820734604656545399082952238520696325354028809019619381912171540388165484126292101122997365899389666530613745660046558855811365700839748003648601878430293513333650966080835297049723079890566869236295875666811779610216761113649266103175912808656142296439980677338374506212589000640060355594346427311367733814840162976263381249470457341647951957186602551780235136735964075124186771929936820168222936305702543791326578129185568627477669780395250959689687079162935329141349587964545856287516912992957713363999558095816074001789499840438279442393290221572469868220291443064962131218242249153491307850705708358885939433239271870633921436200047984505421556474219649693937181526388859770505944391527047508080380871897727685715030970643286548933300878247860929835031374273040220789949222574767270971435998951240127729724951662475128854372674475949541101406702892977707538439682313031093054082784871111340167695360573934943886652226670788018326384731093430718200982040291937811592435536764372625945589614831724602107345375151386644765360422)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37486702611429177889890,470287197922664710911759460,4248764971648702732980422972546,51628990849489162150690555201532216307169138037285364754715782,85080896402675740690495679971961869448,374785156793719442012574860,51628990822559898579675345997012629289607053019465479818744973,422945697620584963889937320550589678459035574936135210264150578319,422945697620587958872167620903394807360179018779113240183914271888,422945697620587958872346026864983052345311304525294427075962115217,422945697620635855204718465956773967023349699592702832646462280850,422944693063630934002677260049766051063045585719992309091555775635,422945697620635855204718259061771403445197568350253172932247196820,422945697620635855204539853100183158460065282604071986040199353493,422945697620632860222309552747378029558921838761093956120435659926,422944693063675840468699343417468344422650739943124408280474883223,6302367049980142602908862995579804045647833380598699693208,51628990822558802810286496908818988559970001614281370476909722,422944693063630934002855709570820737575889302724452082850338870427,422944692671309085674659563480943154372285325111768447145187644572,51628990831543750125608420883063139953301642182525251935442077,422945697620587958872346146647699684163236131956958418324310365342,422944692671267176383833860308753347159899349603877488994917717151,422944692818410696837807065070009081884885139462360675219804165280,1687964714027935174759746394394301533066404,276870726712037031118574760,30108185147923100734633,32173968282603196322986,33945288098829181195435,34535439789602838221996,31584104822205959607469,29517529023204852634798,29517817253581004346543,25385530408289024742576,31584104822205691008177,26861305980577678693554,31436639013189729227955,285340291935891636538873013,406215605132538870822868150,340930363831959589640279223,319167042423459685991584952,355439244338615427194229945,422944693235285401817567878813597247107449862069871962132988204219,272040779628476411782599868,253902021312832249476519101,406213243949297436000261310,2773092083064675681564833223871,2476177509596668168808595821760,493256788495342665231176897,493257378863210619048629442,4278463445251997265129083442371,4278468280955347790035913348292,4090272371908672979719595070662,4090296559280619463344416560328,4209143638755366494641562391754,115168220363,4248752881947676631531862561997,4169524719433412293938318611663,475123491568991181428036817,107653666002,484794307758040261008233684,484794898125908214825686230,109798986967,51628990834532885903344546105906763526703353628513701054026968,51628990834532885903344546105906763526702173036892983642723545,51628990834532885903344546105906763526700107001556728172942554,51628990834532885903344546105906763535165981939768694953383131,51628990834532885903344546105906763526698777773078930491020508,51628990834532885903344546105906763526701582741082624937071837,51628990834532885903344546105906763544837388496685728351032542,51628990834532885903344546105906763526700402149461907525768415,51628990834532885903344546105906763526698778025335488158536928,51629064439222024395850611662235995278010649398038572945020132,30255578934535570724070,34682797512225863111911,4863988756925355242,6302367029883915215784619033475060482611406429080324576493,6302367029883915215784619033455238934873004969131842114800,32470161148247404025074,2505892906980683546669371757811,2416677798529620899475105158389,287752387290192793398777078,35420883269812655396088,1306842482524108239716125168009110086751488,422944691886563602003620652011947737340633311700404404619540600074,24795342688717003560207,91547014420,422944692376977142684393041398151995907416285426719619471622706454,3819512132756706584,2416739461273719756116578145561,2476144861072528324441068770587,34240472021809630516509,162184964378319165392880931968048698657,51628990834527770112368777268453083177703334957647865737811234,20447046011897116604632826269275428,232516303883894018787434974108203700573422718817959403244493926080919112258853,37192960029468036306215,167502525477800362327216208234809529642,28383337876455522838431673386308524621494869624408159784973654342461461804,302267467019820483630142768,302267467019816075650635058,1377629194593401295419422526826369738511670,1904777181576404590601451735373596266451252106767554404403093474050823574726284607,2416739461273719753907621893442,268409573888093161519682884,2476164203885642158507327034694,162184639830051325739460439622682809674,28383337876451906590263058362817883547303472399392608006406821104950613323,422944691886563602003620641122911995870602480872416962404911322444,210375525889509088450843981,308312391481982578569745745,1388492970459206327470186250015796738790740,26714110365535969744214,291386249379750242970801495,264782796933714012697236825,166172485977601756558102564550025909596,308303831273901288814613853,20852704107498876407818934840202590,34978161647371867460959,2416739461273719729718365951328,15603949495577415053153633398124614938948843290946931905330646648592945332550946952552,51628990822562822698014493641885235505474392662629715494737258,232516303937855049735669283848592318687999840584350948123902537770661927884181,411048357058066173695497623,290175256011325970941253017,20528264772325359228424169580533148,232516304018739833683519169627296115659541809729492639217966684092160967349664,696982703330749378297483459456909171987875,162185045507957588559716681241761813926,27610113117841187837215770804085799495570787044651688501887379642708530609,160190797717480926928280161294508758453,2278040604716254222065347827126,1904773562521570642368451696091147670700154110300395561361704038852350872413705658,127827493537127079296669738256703832614329068934720183446759581897302570446505451881141735,8578349731100034710585979920358019613062569943862460208981340368201803313623981774492036911502847]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17282886828440746626768638950858926279031716846463007272778558608426820105359681953486630766557804266079768132935179735059011080302187732406118227964896286931076574724229798507828389275785149738422366218869225431164902033939321233609769774383546099681131407656893539002542121446398451555914449515354479679432330972241948982648495108153148456709631692472020937638095583687679036616395095313218868723243934052106308211075428069816494816180986590208632536810058804470895994245481699604174260378346826771211751184666796007674137453625770909999405805305613652776575400274646263995964594651274562381549191691831072805664659356721931626091307853823886288312360802023929373406972703596364263072414347992460753860360767778873369089877194500032864462320535038723845262077624975475371173573240093769169065859490622055013622363977348778450791031416743580274461881690361230146600050662903712211156468050027123591271764327691358262735121040740729826576274374644170157807772680491174189796221220620120302261861920255974166319091512818291075957001004677195405105649503232573814585858084545434530851852556068237324458926923524286922210713513594565208098484362281280591034212433793783625190863254475898056607004791453317177878454052257562067470069311055119792008245597221202330444548466804914085215088370169356676988771081023182886576636584489234645609081095896881543961364604102326993427744958830027255417363361235123776586392537138888757961420532019809988470590956429047434619565994972904971267086642658662346977427644765413135303975718459102226140071990399942931465669794037549642138390855087749060676164269304800938722173654128042246338737649406870587695585613749220269306322145026626733716570431116689962090464779461422246166198841530510432746340693833424787055593926628806032673443077141987032994266454647088119729591562210992004060752586026069526437492272102150017162777014170299280890433228141262998285872920931730430315718430212717054826889258701541920627265168156714085039641674391487539013520933397293111489016664550695961255974627308982847545912148669854206645075560200076020213517076782582728547008841705568625061452586446123524973017939359200044262769448395458481070161184376607103321846060068903086330770584255337130366948784237967773050475414160562082905312537373928976723734654138002767519578970299814679771169285398573384872317322440172860915203778067426585557031493699994699400842439879393207485202871427550967795039715120675032702489409861348409782369861768857427393755444053346748163461378943046444185484909132805383234850914396567841129329003140631221090872214630266679605098804734947160579377925403183285022053783950936780005857862168944887593107044424952558292949425475444477808163410044833175108252248245324829295595652852912271514884006469800795694626091151841413941821791812203384808323184191040637759942171712044445119783255029052016585734926186457396697322062149400083421828079079825440794882209883232261366024564686430226944502153216246995359698555819767669354341487990828418486288915441417820913597794285863521511904053065303089850146584911150460644515071330142232320287285429829993006974546576558334180222517014739694574606782974777368370014300616606825812701109400497797702112913106439046787798526748396325974447407588759936509357841221912068421878707236510122472483457136652920916792422158741649061798181045584600735155752)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [422944693235285394144461248151117003646139557491384645942888011354,308312391481967185406957196,166172485670591416561234960056685762191,218840368692951995351570153,257527913490109977001727723,2545509405499051036976123713261,297428516934256593191147247,51628990846509525910616852117616491878748098671549587873765104,2971262836539134610507591456497,27585225980556892053241344731944690,295011108088942715088803574,17039685887048791119097532441885587752400951033,37045314008291889780475,297428516934256610371114749,28383337850123833673123761688338327621737262587536933204932956146904241918,422944691886563602003620586675739446615905054784965188191622436609,36455018197933184128771,34831632655242214119173,32764840562511371802375,23041728512206245164304390127392521,28042438110221288937227,290166990302589735440488204,25680714168521618855694,35420883505112438839058,290167582453918325531744019,168822178809387606603971444087015479061,1990819170132204683243821602582,3464762920354127438332129885813079919169307271582429130621470123136791,33208084954392925542169,37192905966481298560795,2297859734160186512993977931548,5709682303027043341339262131244037075901126429,461828554846816746537981727,30992789678531565876414268742539040,2287990063768852693607158781731,301058541308287839143499557,307090477604956506113709864,422945697620587958872479951118890867902085346266594308493346248489,25962752021863400093087530717976362,305895130084535885419648812,4143813095423579949,20284687688992545070144558971295534,461828407020607583086941999,273244834714925284021344048,23041728512206245164304391738005297,301057360770741099560048434,168167626293139806569753700024512583475,168167626213903181131345639724951934773,2080011867345974132072969990744461946951479,20040902584573217726409714872489792,422944692818434643542134731914323849260869195759637737674520827713,51628990855490454453275265197830515937357939459587706652104515,422944692891970475126263099608729171158708741046246968736252598084,304676020545159103629891398,51628990846509525910616852117616541396349670086760583838734151,6302376030909889539674289282758744681987701694128427276105,34241282748907394602827,696982703330798934589699265315005591983948,374785156793719442013099854,26861305925593503569743,1383073708244919693518825412260563230988114,422944693063675840468833147888659528161499954252760298449510766419,33059303711606328694613,25962752096817538851015077942564695,301058836456188616423282520,577178715886279451109385750502753301632858,19797493857452180447155474391045982,301056326780088714058274674,2387036148129485328603557599091,696941492232277942986023552320022304397173,301058097721653175725037430,422945697620587958872167620903394807360176600779900058335888447351,25962752060549764298615998326019961,769331914745490456187966938568841423310110654695643056,305895129976429699126925308,1904778086201980437373623555238709014459264500025372482923294545057039631764068351]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 117857249980988428078718110877578710835061280718307273057321869695967993284200570639938869830335279653437375689814745994079403537886353662968474186514998715440241541407655939583307503048556938945030069069885196565869314581699893498208542085387991719801968833702693494201243157225953548856848830857807677919138537774742910934980230910293593614144551617620467970000658533977250093126742076334703527991154439597821113981396485794608330700147210830984665734758673385449689059967988491210403553877164701529662222778216161536287989337611183483835402496991904060118449214619962174634362230656179363032843017803277047950975521737095875341312176681252505051811118496159657121240781796120911040740240399940409299053038655173958299182843025000656908711658829757066942798380312190845544889287192828476833652989349265013970750159081006343903933631644959418484396509874177619244632795123603191766046768325181153599894111408199365152555759136749929903454336049016876301717922523627768656407394287642926100616310586981448377409963532161833436520867423651314020655828952656124894320626012702169201994032707689625632808936901621072553427810960006546359710320993830910634012125395447643393107394807773131455221082415461491080686845924145119798653362187212466018621599787637428706185405850884468040766875113450159966381552377951557185098792581488761382346865145884345430633634256339333553323820523533664686387773779967451590035440922792296966039531254206594556328316675534385096011287349825892917943436364538729136781515147844000289854820876883340607115201179795172362143034778689175496759446542504422043461765649887075027287990796129792605712381075989118710742056415289780253644882486227666610788414046468446688584879718772555566155980528003591019443017866940578578842432386549575598491694292451523503784141983267012697191039396318483651833018283013965593186388442165138530848198214881140299454116335472896142411337928117355578183917340881398142751926046572494270849308466405108262815657377766134228555995454055107097377923997028922312672396779781891014959380423697431343853335959269007864009379983352930520532154548021726816876347612493771618726656897270853677053150073520107015838068034268245542840611637566593189685604628705722730078822978563256579218927539626104829973709838237049327633488403270590518789990160228953307017099553805995706849551669638237280543537422263819203887480227820261568539758944559442472401474421076364535894357650001275923718390792860207778632452611020091915902246475801758694856043833333972049510042971745409294768748745798075690057327505723527475852144406944941616603793460948900738291962360799711350747047036371389008746735573316194308136451774664531701409250459893725562470410476048825496071808453160852185880052720257699324214270946570397343005885950810537750740562349048072312410889737962235791650192787896242930440559304713340902123127570948307815935073302761995737081635136756981955217803052794009425048257517402210475596928543889948643349862854660352549909455313939163944881174717807586530938847878798922269578328505995795788569479782063299109898385053459644689139043838219930)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [422944691886563602003620586673745523403457583540380402019459831926,305885979526585640750291063,2416735833167915194939288623224,2476167837747515529981718927481,28383337896205996949264681308435763704349132765898597344724166594721126523,232516303749100867469911059959037780243835242117344020056173722311751856199805,2476167837747515523384649160830,301058097577487400984385664,25962742157029450015565003040397441,23041778062448813709110373809428610,342142536692963524563441796,95841982597,28558890586300848794977315641628806,2476149696628070683185024571529,2476169039441184532649277724811,302264220284781517201021068,25962742176372263129407868882032784,34979170576848733149329,37487819466748268157076,212694653870081251430629978591428778133,37488107906035924113560,51628990831538268513208415349267544887582221818359264446421148,3464762924773918137975314915983749958038357682808799766268639097821344,302267762492004611255802017,4486124022847379623,422944693088177802516703018711358525729085776229052190907425527976,295005647204103770776639657,36749301299813494134956,257528356446190115056556206,67797524626382444011397843746247809200,3367337155682124784364033808562,3070196483124643542324197759156,33507511276721658901699567054592192,3169263123504034417097611057346,287758586387072645086877893,3464762920756131668612069940346070810197185986440819645003904897161417,27894846130026611873995,2268149173217337386396398393550,243021246520722781740603600,34481304688683962324103680413309137,2297839181240535331791886784722,22717170333585490806856248589949139,37192869922289237235925,33797822254624552360151,276871759909884328860096728,273244834714931881091111129,227305210955804590183979226,37191897052389272590556,227305210955813386277001437,32616690140372225661151,5709682301696517132684382637595283649372756197,37192960029470452226279,35422018535405181606121,51628990852499490371217557727874363499949391165821855149758698,769332646120822550648712849360333685567700458695203052,37635645810052944599279,51628990708809033447707591146697431783920803091681806878939378,37340443892473248225523,31436639006588096059640,37340461887071689808121,36750039923142027221245,295004614078322860752017662,51628990873447924089900054705946899859146714033373820989905151,272040041236183747312163072,264782796915679820830972161,2971186667866548685143282325762,2812711000024906160495431031043,3464762926379948932901491261515240491512026937975118777846720541661444,2812711000024906160493820418310,10304553583165017636569135665092871,20528274684314353165447461222390024,20284578701906152033814639065143562,20608176124192823071773857920719115,206050379892671439265848464571390040332,253907698650631607918955630976775788813,166173297363152648434486575964558792975,70456386216586847059251190246918002960,2080039781052617337283866620197561972005137,15612209517943605191394862202922440310777485586,128617809089700860333219428829049656055407378110743,305890702577699229794441496,305892915610443749014706457,37045548195469024041243,20203577843105996864890802501654814,37339633152170874706209,211586961295173613380835618,276871612173775768615229732,19797493857452180447151076344535340,422945496753371339710406338075370141910497058644246871410754885940,6302379023331949613518808310096711247395885856704831592759,769331912827626369114333199808901512794222008457926969,2228535088418015971499210840379,3464762926380929813860745558648359969575924766722338360728276291197244,3464762923367455030390236757336799372332598382434618948285613720115520,422944691886563602003620657462447377544659101980846413139969743171,691534862065506381993547226121776928299334,307104351141907758395201864,422944691886566596985895591977410063643086293678728731794741303626,461847149182795861154797900,422944692867474494638461216725453551764018550591234556046682790224,28383337843539404914163926298974344444063207999943213838439087396615002449,696982698705854903083654755735878830332242,3070244840157428127491186432339,422945697620635855204852270427965150762198913902338722815498164564,290167877313593128732334422,34536502762275232356695,35420883443539787684188,51629113479081157821609428983966854361310609283249778470066527,1822466577016127052733388953952,28383337848475918586127544425439251991735097255632726404418560025623959907,422944692401497071338247263138532175197632054250650206398724348261,3783299521305050719057461844327,960849276335010646989219394831348487276977704111642989,285340734711847580704872814,232516303749102512974468387151756329438173614464926330091301131538354840443249,276871169560024181851691378,305885389230764286928853364,3464762924773967288589236276913280268841651859230201175787636739971445,295005647258153567937763702,422945496753371335690117169439151019573597967451116706983922538872,422944691886563602003620635678394125224739301207558588394285996409,32322569069099636365690,290169058301530614695238012,28383337869867477831303222973453764244053847582290835489675733935097551229,6302382016487302850871107865422110155187511635022338496895,37486918810581583501698,290167877601823504884570499,20203696714369596246749858442811782,23041411559657060924858603296430471,232516303614274805056830884241197829718434901651173778324992811495747794934263,3793203037191682791815397775864,6302367043037652986437985139229016492146648477616453884410,305885831898583260891945467,2270597906609314038358243564352740782643711]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 28837470639410124938733134967661494394435434813854853703682433386427199888519665097296827149791419927225913527758172342774887758162268196613185775684175198427826122466782550546734161833444182255541615583217362180655679167497524884547169208639791711218393578367325871334305562891440597926479364287740169598681891899186648569557118584709437228213808792174292692668126688472849683788441078515895402316512872024470760369920655076943277865042151077445390229995177355773631036557120610771257848097787041112073194835844872892046952882067874654680257817165377919770596309118991359461300419104383177094107048768716806412446644164066253931547028150525230013498066109218646386117669742302766246932213851023616157088633021595644408662166756068882982753385632186226398132510821710629445053897645483822242703431658784880771127020457012711638759869219104020900473567215364771201478437915670296041976093743200589478455159314951741672450263764331772306096923013789182984341240221987861618144164214985996536559401624840241351467274180799240542485954252716852084473480736588190597925567611701046865875005277297799943763724820251564312107831381072153034932642226974124778099138133972993897069517559399655615446384424532708461838502722497020276522637818871075759635578665162263445081333008394434801912821514018528547092460526741349707629928734711626216248663567843075231646473292537509505362072196646713032367347187473824226314678593224041684508201971813107790583984996084744175113255292770893397103282415265377652609418355515218959716746350349045852080724547304034483051189631739589177197693429557222153761064238385165498199757700368595527149260305770566204755398470812585991093885267315426039644371397242798456671758193103237779976226773713440655098383595810452954211956407827500718658149592392357718759321355961975132777610370909544566294022113411736593871026832529791740962195993438417963570358740967167490077752629760266825334531618476526605462494528194161336030666112767648552049312981362543889691373601564810318868047917356409815742295181607414473365054311280095040524676961871175249705142311499194467013370704989854674199313525089948406710793287021312693947282968539916161395061912724099337467940853740470846714703369882408326962075138667242228635414277288085837840013105428545133967366383227462673033316987538313103380442467649172146748223655282692934416843434055325680490966035899725261351823312798723815698381892002843837504660508208380038351608944776441471853541242857205019193948184044572355939955097573524582242449076793114669229539209142795064597513994385435478349130975952421824179160510111378488504822820074664652090509119617378498887653239054852239424851143854258283970900979190812672302493499858345832803599295940287283217177213421589452142674726208373202592658254388601983626731238707794515994920636329162335077658404599709657472369929628865702241413809949208967989691091826490726181237580426622342286805815530450901075101992784141158894941336950503890468450883339218880085288953596277475226727741843584981246944689589104037638094789060868031601824335362167883299662368595158258147444500812147802869308702479249423966531300088322889416989279665633606575859203969421158920212497246993235970886840762134276417855296754776120549365216943039128700696825949548985973718428169520692424230450750168879378050692339792973685156039157088918904893020193141209399678579265784022557143809799665785148934284)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [213351478877943934578174558548930468354,276871759909884336914471430,256315298033421641660537356,422944692793878787889433197917089767130434463827424298095189334567,276871169560024183193868841,461828554846766162560096828,168167626213910435128985185269029411389,23285474029140240649479316111661633,2466271563903627561574280108667,4090275999424091667344141687421,253902021709162212166834814,29856974723799454220641849069542019,45749042318667342387845,1101584942323214181523537684550316764228653585261009545,232516303317707163190977325178950698541327066170417569779609947049017907288716,34683914569881133914765,673062992935082080274830103253112773160397931277492844463424477840,3783299521305122741461758974610,191031531319292801675958931,270822702007711306288634516,1904773562079858863008010859451259048691804293234634301496646370826846417414167189,232516303317707163190977325178950520113582753657620329191524399845403302959767,640152901788657959431730719601965762862642583648136225759336471192,659898956476512431937590349792653969328540199706425339784096291481,640152901788657959431730719601965763268747369318822381423912983194,646734920017942783600350596332195165288678312781356700877307419291,232516303317707163190977325178950698541322413710064076797353282691084536912540,232516303317707163190977325178950698606664604338284144714649091558614296107678,1307904923996312722560484235333403289714774253601399628229388872216502134912273458074474453664,170826325723077194626942655288006941350,168167139436072687883373208985420864169,295009779797226828402891435,1904773556778657080860486247874950166204338908905350286244004353228318307002817210,56377825827973983312571,183777976978065778931407557,28383337876449496060582060465144274160942040854461313522857497309213104838,5709682301696517112872505862614485828574517959,411048357058066157857315532,3367337155829698736953710189262,1904773562190313784251792591501489306921131882477582727505759101044324549843131091,5709682301696517112872505862614483629014391509,32765309057824266590935,2416686261453242200233012402904,609845823354385513918893538396324890155737,33059159596418252839643,1904773556778657080860486247874950166293656227233863262622896884634659475738008285,85080896283817785163665322033730820831,2466273990020326920764349258466,1904773556778657080860486247874950166739622130543639110314872524144156531235166947,28383337874803991503260854423301531751364601562830756359719928327029299943,2466271563903627561578576091880,2466271563903627561579649997545,51629088959151407841159697073225786986476856282942095364102890,31732093114755835894507,411052931922660649335397100,2416724952245188803124070226669,3070215825937757376390993779440,365111831775401148487539442,31879288760580645821172,31436620943808122166009,257528946742000473761553146,232516303641234751723981524035864755569800648802860410487502667974694314875645,15603905004272732266519609455317458924570531296023196449581206150198242343058320300798,31436566948994058132229,28558900509164714169720502517013255,304676020545159097721559818,1822452069758609631605758139147,35049172547131139054781341457652492,232516303317712100709010161230370445637408137063085000232784885051091632167698,301050276356226713811819283,422944692965566178952064809080047602299604209327065791484161596182,304676167740719142908238616,232516856225858963534887750599034814429729635591080801572727384752652398009114,30992789678531565876379096182627099,232516303830008681048837445832431854113585985169322303943235011217411586038557,127827493537112602634637808651488201718594893531632982993696512256408719215133312236296994,257528356446190115055901476,20446778552776890976761374972975910,31436512846421143690023,51629088959140081203470382575609708429023305089539761886894889,51629088959153234718206360701873541592517751636716665279781674,51629088959148850213294367993118930538019602787657697482152747,51629088959151042465750364347496236065268677212187181380967212,37340155633507915406126,37339525052583531092783,27747164064665387047728,26714002272551601183537,272037974534283957713115954,295004613916182279050861363,1257880076069948437562737531700,2169098254481609867387779128117,3464762926380929742020266754190913250793434584928439136299698759834422,28383337869871696166278026289053466121467254549028950401190963714280299319,28383337843539404914157939622669414836481176930260149692969676377544366904,85080895838114635157125884663571356473,20642761753455150035600143246247754345737012233436787194957124578087112878504907316026,1556470559302668591937890006905215938570628978892178795040891780854590551465774061050457692987,51628990840523947605210509819884375663673044560125980903906109,3464769509403152025505515935599334723828463751185676483918254627003199,422944691886563602003620662905636101413525598424552744108312927041,295005499630151183516179266,1904773562521637976406499849763024398927575042126070952240144241790143370376420163,15603904977130758806409103342517999049049154117089296439641958818164179347475133569861,28883300218163141336404689796864838,220049294332229100688907080,2476177510334555939558418127689,1434201154893723738311182230719680676047584298474441013162827578670510087039724013857310415693,2377064925607706072445066189647,270826244791447953365310289,26860891458071700478802,3464762924371570628695317385424532404284141802755645203680032302472022,3654553748068741149434301127511,769331914433307249321043107800321293810099589821143896,696982702600533162113296851814684260571994,6302367029883915215784618952355325585515030618692622654377,276871759909884330202274744,162184396035038551722666573627296848829,154206675261193696308501428277889604542,422945697620635855204852063532962587184046782659889063101283081151,28383405305946696702249447416132059769181420645998227647892744862098693064,232516304045709653980934337158548360965795337338159092305532116356986032790473,295005647204103772118817740,295005056854223827994549198,2297839181240535336194228263890,15603927260781852284213174821322366805785172547435727567266276714811415024527656000470,1904776276950855777823451106674588402938891857960157004303732717589349913397730271,1904776276950869257796784682000472412795993694990160952248322732897643247677905902,220049884628039459394690031,167502768866715606147261295601824963568,1904773560864854893896758007141454987277414168523710697469547170822642657926224882,127827372120324933912179909077944128773569837374948033139023434841706496038791651770932215,1904773561196138718542705068938323268666678721804830392617902761922627521634802682,15603942082167065751298561229126737608494108841329778926695925242177613763880005049340,127827493537111698008940647056229536883320764448367923728753368054582837332655543793130495]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 65438846281884609329845264076986162322324399474089905693594884020752266357957501048421880361244836875388673804139333744851306478301437525309262456059146605260796234239093737385844616422130362994442221568884950010928852393779661314517131347247635766050717432527974808265683250216175032295894356565279180953319865134131506277492020555336901578077121103555890066887700380072111800006909908959078086867231163399568287328645865399913258129030683706088873205698326297950618019879368587510507337033202614195845706687548591801685929697543229086178799554609761350079352226287913330065271870665166261581337504605526520675920404727898902117209482365790931113027211442803079741510835127887270707758689718581011803808318897773224383859181314384742311082109748982323430578457514983209121549882175897220397523462030715010859683001748265426725571042782906359876011258232545579453982388811101808452924173235362929597669008327078256665823095544040215050160216854510690110714640885999476018315370764440133957232414928712070812296405519981536946445644077751188191673092972878589475464471985913462295758676884165710046864450247339868132577449751829018272822170885282262626791530564402598900928734446774181101807049416274568911123917989989754964177128877408284722829465609706298388586662698153027787226715262599125048844707688703068732409583097832775318029386219007096447483928434739916600213155920674084740133656163166259343311864566636537142732819588819532882864142836228269381509410830181876831901311007284980323281035981391801328158879320740462500661681865030688336140582401977335158314013346939314745308742990962861822313978899002517456934462518885920239104613650241365351209160206132683611018538483795125262865287670225985667749785409986183664954868115597291487051638952932495434056781232616344420191535339410418054314933960953698290326709188772465475583862612865314455287935649826418599275214848466416793671192309271124603023467173168380847944606912435300631421322215722418427648022536592337548976361697132240668126699380569556793145421114294625712519715489134839663768957980123711195449350019492737482522332241030691097037494901890741915169064289998399792370006714024869254401059887045883566729127350838449493438199026633427125231691728701451984417965757577588684029879604326476768155800638760714006477038757855397148137238558358374957812794813211673599306210460850028524920342206765849075992539281078689355622361862078101172367845146836422514334796342266407442735636803359294826846187662097776767819439692421167186891834089033661227550718944449997904784773350391766719630230246510967753225809589373703294000068707971275716262358273313522946041846514051689782005828323631289967297453738017635578463528557446922198807116645951330598677586293897846729001934670945452563166658979679232308253159720142327085790018823582840703537107970021865871521845160368224146593567634884104529129066356170730423982208991652670834738266042792393263648675076427675096042391085781278897727805856404162280648258210626815505221422971170482968534290105739470059633874483997023778528916424952330585200140148769086391306912114165272706459600519947061745131797039381100963660926580765089375388639705049585827248868650610402112851281421015196871511031549960979809903989364855341855445714659384124919019718644704343031484747136879292712099738794769104716215441604202686688452925423201401934800876105680980625276053072798178498978361655370263551388305427809866924454730890999341636247356877)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1904773562742534375126048310062000554490732068163565529179121416963180896275307525,3070244840157410102094338923526,51628990840523215204109473764654248317916554657548227589348359,127827493537119840744494561337710462707765126494891223357357725972041914107253084209978384,15416493386689754300513593473178643,28383337861639955044697192762678967333922017104640621198102689296474348572,1904778086533655260231467511616778249459106750246070647072213639072442029351803965,70273907746766854625807523547846835540314381591746908876439242806664274056519096325661763745690328170,1904773560423170125496438377185364913878744943598264748664361504155830607070272621,8578357880736456214913202241170581731938683474785448192441277491202115754027890907577008962575497,70273840997171484531245532630706104788953501678329466625837712795000468660522314481204365420997287061,232516303856950527165857552360635164632162929664427294792544857881407048817815,273244834823031467629714584,3464762915934753562508456689446274805398544774415743277967742948252826,51629137998992638853186563019985291481644986542282803885546655,1904773562742534365244985319612304780031608108486530170435257017617979963870190773,1822459324789465032247671528631,24340010752750362258767647353642176,232516303856950527165857552360635164632162929583228328106451978852311669578951,232516303843470553832282232463301657088657102417174920578406412853799413521619,19310735823123213016855819340979413,3464762925577558910353962203752934776882522586083212197360346894081245,3464771154908150816175537038583554917518855427600018733265305576840416,19797731541939723078021076520541410,257528946796050267701943524,2525695110135119783458046680293,257528356446190116398079206,256321348637542010306764007,1881894954818214500703236725993,2416730996874286876269943758060,2416739461273719729719708130542,295005499576081594338942196,60264688847455962709310726481976117807378338386859294433647863,15603904977130758806409103342591591762277498068925623995620955439429852171041057447189,28383391821025398721685727108428401754559776498498200617167379924813520158,305894243776030252389768564,51629088959135331100125271602207129802385680925554289765424573,28383337807337300243253958864730579728560020588657552638984358345762053574,1546391966025558247244066780049641835208138,12282972616882212164974330921319506229612098026485611830728268842377464822542488355020870007332305,29856974723800339592255804840254934,8578337480533534334616460038812226736513211861405395613880786267305187167585430499889590747471333,3464771154908248895890152455470489851728593047387770332569125327379943,3464762915934729027613659846031317346032884215412154822820065620532712,422944693063535144992311249947344005543942780208758561723833556462,310731276336919576571026929,15603934671475121113559190036384448797514567297961996580202407123346664566909412744703]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 35275165471041704462567120033203748503139661649292441286286848650182546414563974704338603450806247205234319689139416487279642525700088680132820851710936741604545476763598138095534605925908532043210345314563482991302065063560954522550037639730361484475510663273541796730562971872565107154818868024029571684303871104949739487893240353179065018360339190701343466578372056877224201968605818436351079617631883439559698653577136526786309006356063021148670386015181729947526131995375327785113878853874208791180804861845974927210548571889464446382975922137684019020615633104610949295423853852171013257016173302155104831185308479745909994140733354905614254237897396198621952181250367882661094805362452503032418550491927772097610519732804808586632388956119209867442213826508412141626844095095554056715919584670030163706203114056967554443192878601502501381848217184365731620020029840953677917218266526589605610241140325550846855467217873624368029088883645861661681168884914510338304160257318559233307574265595040754591647729215428425274482444735733919044129836131641564567285877049491117999261132884829352177318421930662777375135897196519786473162537448422015586229573757200475572772139105072150844066065123600651199147255314497636313688538486680165862458270902316977420146403920261086532733415294178968241099070850324435268791596752813883080788760146685253693639629190183272035797789072368293059789472902925507234636701065897459552999272113071298059062688351762056112696899046102029603133485980956499570742979520114724827172704800511288618115384646073748151011015889140196491784201633266062752740063966061964708965025590987774678406402074347146619571314558033980446979390946919159968625082022416586982672579223237142384945359640343017970275510297753538162993380363174434297342725557050200798724188579095044249477355016765392206892379499513206891514605781541914267194658746313390779906806329308473795937985582196628001639698693611199008082207544436542118601952771162469225843330040865170217002790483126170407357462556937437944849000895453814274249216748936831415028560806244655909799983388122339356890539962924827697914226259298061275557977243889045781171730482467281197773416515388719203339860813989994981698955692687087855825925533605386706154952606718591565638152595428514174740554346896054061820477856860281515479575919783753300611711311728886720821172518178997950017930060191763238727748828301113521217092762166897242486019510864885574573416834702773850917051799043662245392522679820461876186481403613871603955544993513652667617029401780618510633542144632953241348939674798912955039547013542059078383209094646115030271560621480523139245612728073549703526195614007369269497670636606462517780537297634388469478406263346131531325563038244849514506863617682033324956997286420479950947661461386319667505983773019445221807657527080388212422809252371523080020715348016533124985661065431674227210398057465286732898578960804585640336647347304484313542430828542830506604078769837584520218214227504210140189)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3783299521305122776650426031623,304676020473101509591965307,422944691886563602003620586673744793216902392418385301053672791676,2387028896198043255503705382529,310730685896994037305712258,6302367029883915215784617816510638533861123463046467853960,20447154954256502023191889649475345,2525678185025909017308501942034,20447115340175244891023092877500179,307093872112330767941443349,290168910637725959495098249,37339579102378276298635,2505880809309907299473466859408,422944691886563602003620624787364541741193831024208665290887569298,23041778053987071111786897221492628,422944692695736215184497923934694335630318192012847896745493831574,232516745797919057979085523455472440745224360267428672051270602288973451534301,20528274684314352480884928457842655,28383391821031826596471385804861384891953553740579438408549480613052063712,301049243176385011509764066,167502525319324692124102191981284433893,280497946928776286155481062,2476164204180808097878546817000,168167626293144642125332160143993217001,29856974723799454148540266781777899,3464764572890117580033120475904244556180858019959170450948230906552301,256315592190391944733564910,31140950614475461435375,2476177509301538271429877997553,3179143669062061910571241381875,1219710258334838891068355997659837873004534,28558900509164714061609924083752952,22717170333585490824870647099400186,2971186667128732985183248457724,2466271569954772120498770583549,2258274672583627942038856703998,2416686261453242204630790316031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 27568341298426932893375122175649423297549487536703901100176607108894058568660298790242848508259902157614159312090547714726477873480081837903065874069344206159633378618760026833535346954817818998245759006683373739301711388460143833855168272084178548129217963118747435276338336617642361989767813736062334175724280446754820397135453827016633496448611191483335948144357587674835716371519553057823636367432932599156168853427536149917818087461051840503003751571654969841059668585735003561749548301908619254417574133629455153916666336728127428796858650281961029650002911427907839863834708576802240840809899363662428589536682294424433697182916655654930929963652774680055650817417741821416654576964574118033576201929307574303064034249740355642588566948272613427625094526104745825596908758371616689140188273273630751259997022045139621141291112978729087797920139720749192361197246907941994760318536491550515021397637684440909789865391028918341712837549189260981424356500496173549429718492076822123113429508796872418066166117943008286559207829074957375352931943121405481557246943322162192357692621400455569018852171630261178801755349778298329208258400260290148371599099539377259877162675465315578725424250067657203970037037950332582316868888116981891871245329445030096899519891960710927784736094929351611254810398402663342267837927730670729816535324810400844001779977065057769101742059961788459295229641029823870936772486572216930059998612398375512578570499291055042949545554693282027651080083995543404079272294747310587860093614935402265903678782823859345738858637079396537848306498161684123397481685117981673336366567665210008320800132044391691531509537432589611906782071764717582733655132718401313158211271116779337980691528700599349292903374677331442358676002079331913194108687694319857408635028948304997831602082527967048964896117124588845156022712085133046825084086034292172810006456946875927140073765278899470137228633146222299672903951218831786645642247440703049937613696574464604336903972762589917694334350221432737402596024932834725026046194280402437995082732722378741128613981453110808262550153097913052576864504436724720999605037763288060143616083521090803580840820849657996977874789996721506895368401003205354026798765312223489210018070911138652812443663670080302536024667619097157194841040571411189987409552447396495455151667951012902462458089859775344546512414939861974962293120088947906824345312641006051046333817552013840925267169984225030929727393379806900610197517599370918894569014244095812761992347144611105376484792172327910899930014078290137610864641856739499649845711217020250456727075103165372690126117400356338191148145775740498681999302341136684677298878942797026163923698339036769028312512246204001178526141374651731928762800984720564795959169349082665118242476472767027009570798062235533010980834919435183452276884250609979684866391076474477568173395323164788596726732528080828081641476282156111169267642382695222147631725136844878725841402464061)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [301050276248127125394169861,31584104822205691109391,3464762923366940096920902130736566476420994316181681984105904916570131,28383337873165919990701497457850523816390389162913678266600622063805702167,18824057038719933631408865756586009,287759176754980183470481446,257528799168006098885648433,257527913670269359289573426,232516303654714725057556843933198352348964347012562656529268434075797620170842,27585225986601521151314490605477979,2832594207260058843005512786012,28383378341052065146359843097723659232546355846331797147493735839503097950,1388518230497209830032462206716756895015007,11285538356792150249770556492533117553478312032,6302367047422157898430693893840070990295713709366365298864,422945496753371339710406338075370141910497055397619914437873803442,51629088959148850213294367993118762139488042461623721395134643,51628990708809033447707595799238835661766825076197345494737077,51628990708809033447707595799238835661766825076197345494737080,6302367029883915215784617816510638533861123434459165532345,769331912827626369114333199805274145039517181739770096,51629088959151407841159697073225618587945295956908119277084913,422945496753236632372137016523349326168402068222749565567904948467,51628990843516371137209764015436509555269026969454555907924213,769331912827637261473226036563503335567710709196169462,6302367029883915215784618627896193048973011250634250166519,6302367029883915215784618303288479902423885951214474404088,30107896884559181422841,37192960029470448066810,304684728561435147316404475,275659882268902548737270012,34535439787401395216637,290170534095339424681730302,51628990843502851444183176849543548217980722950417328448119039,51628990843502851533413380897958351149560800584798392405631232,6302367029883915215784618303357832349917718383079843602689,51628990855475472857197933555468173981673770579607524612153602,51628990708809033447707601117449021765454885746112590221582595,51628990843502851444183176849056770387493082860242594417254660,51628990843502851444183176848569903407188726928468630028853509,51628990843518564460101529899283725876232578481105392093798662,6302379023331949608074290277092485254585325959728776257799,51629088959140081203470382575609540030491744763505785799876872,6302379023331949608074290277092485254585325959728776257801,51629088959153234718206360701873373193986191310682689192763658,51629088959151042465750364347496067666737116886153205293949195,769331912827626369114333328589724447242553062591471885,166172485690399667443894345171471868174,167502525477800362327216208232658149647,640152901788657959431730719601965763407366424964727724167401709843,51628990873447924089900054705946860229344697816836283753734420,37192960029468032147733,2169098254481609845396737532182,166172485670591416561054809473175429399,37192905966481294401816,28383405302655686410503793507409987853082067433812831693437891839660040474,35422018535405177446685,422944692793815930165513244003181343795434383147261303010611863838,51629088959135331100125271602207010956510408640825450732364063,3464769509403152025505515935599334723828295352654116157884278539985184,673062992935082080274830103253112773507045324483248526148904853793,422944693161614859973326559119484031365538371802726883828201070882,1556470559302668591937890006905215938570628978892268025254909811313723617804583137341768376611,6302376030176596343492754903198359991492244377935551570212,6302367029883915215784618303288495618459540941393745584421,51628990864454938916969890785591550553228233203287080934744358,34978161645170424455463,2495990595001978371716375028008,290166990302589734903619881,20447115340175244891023090726117674,15416493386690197022331776322150699,769331912827626369114333199805274145291773739407417797,20609394359964195538072475631100365,2466273990020272877568820814286,28383337807337300194211099265008706424258728467260352879333218984032084431,671417488377760874232675134070555423002083143456177928289708319184,653316938247227607768970473062424567447273048934208549792873619921,640152901788657959431730719601965763407411162009139910886084747730,659898956476512431937590349792653969467203992396742869246268056020,659898956476512431937590349792653969467208828690389195715710460373,640152901788657959431730719601965763407415998302786237355527152086,646734920017942783600350596332195165427346941765320556808921588183,28383337807337300194211099265008706426917509016997924308999785057385325016,28383337807337300194211099265008706426917508908035022335494028282768564697,28383337807337300194211099265008706426918482711333576744701552069272576474,159656362792518642890684110758472081264011259977963113512164417023367309060871499589525980,2519868378107318119580095611114227826210182403798775259299919171537928372892606942,15603904977130758806409103342591591764835348979820974501308626871036789805523697312223,1499386305771754414669718130043885037794445562431582807491827942782516361257649110046018019809,159656362792518642890684110758472105792920841482813456372308569833165113195985984427958755,34156746505225290970786595963871716,304676167236186241732944357,85080895838114635157125880259350733287,2080011867345974132076659447647800379875817,127827493559367302392617470680957610869408462309941136854951275398296965221951359243166207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14403733267945936840715812333867404635785780678956899557003297991768625272452824248618451725902932944359980488056536222297997574892999410914358777516862375661803421166126558205376727629068139091826261176393448643252782191817725296979284618879557629266165115093024203293664979147678463537403288731280186230852876897143392277346280830449655362345975221920005504344551439039634473401443028868330937947002831359121017929068525813178486078194997314455389600466456269116948665211688343381800095977793943114337759477148053903374680450112387498369129260255841167814228133289945963182045748089253114598755380204097211192732700130240330225838290781641610842625508377626655469898396270070017714218687370915638620324148436982203713791597151717537546365119667522324965664558033761079074495732628186847630687701859787786620202002764561263064234979455695114509947862200090802969407570664897705280259869064822880607458552544360983402682721751236179994225578848375224804597955591555448205247137479354115192102646632297424211707300273342456696485374783158346388433567049747507108972533921642038051840553514718484652011174280182563297424895109547607491511867826237466053938294524402034348717538165565403896576370613215337578670669358455367871319887829097670157429703422683643913318913891265607206372147796618505444373652116232452934364334698210678633746313839800121590929991365351365460418416789325186084895773857688485338733596672831699394173785592732999355154707459456637892147998575666482756124434113063185561261031208177523100356843780112591483256770459445834223685315208953598393704243945394250413758695916769641666588601208220342254217947920078214055844059275173192691975197196908525290153331304959808309307442009255898079459975751299678917780766965231475953797754743747385925883996067273810480205504967292789859480087827098093798111210017256017881896718224044298015364082590318643547062704331706138075437482093686625090599905298575837753037505774083682711911074598773990870458692958686997673356052896692399581003222087942719429559228958000754904646370238055973812272677548492437213933864926044927334886498549380825159756748343080356422879243228399005504231437911404131786963194251880197620450944644090102755199514868447049723775223897298616158360262162176311278374819578530321863205945286073625476451413694659693160068528588458648048952729990603648299139672004859123531452092827165736656908876119315293795190450470679593030854436857426373969057666957220844995362815702127172149147302000806973397349324398271343368085973531026555848093714900907405884744304289026014588566374531107753821639735852055758801122957848382480785584578463435725957553164835572942830250793151611582539037978725866130187845858896585872454956047540924592102205376886945537507567011688757645968644824406725070591392882876921247677735560492694153560315603670708937054065582640638620612763172268810109051280662825271299357253853128185524240503705578898198107105361429088469780050941279216181489687630115623690319443409750506040679151253283445255033988114883235560947225731567242295753671200427769573756941836141768880181527927635183944476531817996766804922760250690312116482106712171085611896353291314821869443256538956554025478602685854539230211367510975175381967234024064)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28383405305946696309795895136468036441748542483835451628652760242066465283,696982702843813119293798148591810379391494,20609394359964195051679295279473159,4090275999424091673941211456008,422944894151505954942167420848085300512614693504971678111601959435,577623728610452129829841890664786444218067199115063876078837604876,28383337807337300194211099265008706424258728467260353764885042907675795982,696970071039894946382862043457019874255376,10385851581423638838244436716855829,3169280048465509030704834191913,1257883702847407281449993216556,6302367037191646437114373466285492710979025141534766834271,307100955878227849151521377,20609434049005937648683081840992866,6130640737667852817197525441726031943270950080633943925358,118124522981645687676900880461770210113005342715048131710717729395594582193134964758519812498005303926,22717170371062339221214503979590263,127827189809801898580766004333885878614145182519324195299353016868244808181880099592512147,28383405307592200572877957332372344817506987803992492664838304963069125279,170826000966845093287475787995997807265,33059411797997385589410,30992789678531565426005931521188515,270826244899602522196091556,3783299521305050683868794790598,51628990855475472857197933555305785955453695068661567078703900,36749175161640532419358,2436561008569273250905637692192,51628990822558802810286496908818988559971920075665036270281505,51628990822558802810286496908818988559969854040328780800500514,51628990822558802810286496908818988568435728978540747580941091,51628990822558802810286496908818988559970444336139139506152228,51628990822558802810286496908818988559971329779854677564629797,34093528557769791251241,32322316867520503620394,422945496753314456238421672018689392003737226646033536669482656555,37339579102378276823852,31879811257309774586669,3464762921358267544592146561238181645812479489279084814025659790566190,51628990708809399046129833005054919602511227389771515132027695,302267762221753456221332272,308310325320554326405620529,51628990807584987205138906730309367142372826173443345428161330,6302367029883915215784617816510638533861123471842560877363,287759176754973586400715572,276876482852898336198140725,301058836402119036642304822,280504588657459513487663927,3644649025913053013596536546104,2505892905800091855576773010233,3464769509403299145077073462507493272943549040598075977606136427619130,1257864355311836881521593852731,232516414514084532576829542600361602681573822651827513471326129187259992154940,20528215268028023045654385540899646,28383405302655686410503793507409987853081905154692693486624166629316928319,85080896313541645765783302704748045120,183030554903778615071987076421372660748732698842403782986758881303508374517478055404806977,127827189572655176142103374582711260564824693453688907348257893872653069532056464449774404,291380788206617160766235462,3464762917742656942014436166263465268157973500838215333049891835257672,3464762921157964259391432836910058327589627891371213647553180300387146,28383337827084359340945879201208898764459493655751831026687693643641168717,3070244840157428127490381030248,422944691886563602003620586675739446526770952924114900829086851989,2387036148129485328607315796886,109625290238385477457649492281969434623558860055450,301058541290275639657800665,422944691886563602003620586673744793098050476650136104657602126810,422944691886563602003620586673745280014539920688032407082645758972,3464762925777347163309387543973273735210268644363985637476184592655357,93912587314564183930700967850357395462426735158271]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 14479972576613200923483689293373803227531156594941274609914832142165574315920116814458336634747613842861802302013503978218749291756444597909325964714707996816963987429527926453822473386393705833198101398896287892148293473386788044499062759285562791357263929152219389465164044647199437057120579164007886770483872259887143389053667586514219706783664344166927535674957669206691704689569618548646789991817171405043195357477516800126524648479165661920373399525593842502749612004543552844568683782013941682616956214556068736340038694560479323048284989636940399544099282573257147665864738991794281537686320590248077463992091674810019640361996546086218180356690070237635947072808760427918969187134263337730852175339899436696317491484856717681913917467113031372616605433904691883480036681562381157552617223674095034804765500445627555389179583394933258525489353505493845626652279399367000899600603975961534416811216367387017982286198803881909311876018391576108042956505968267121023241059470833112874731443410674462751055382211254512760119140896153835845051616476868941333133604346531923216485484931325583261292336461761905839722141524318475168997994121437691530627697771128341963445655724217022372312639671507638637930682134062053020622626116275567468406134081670464480910952535804133052191904045432446287108903867969450155811824510651699910886342177543053493111803593667868371528212972508990676539351824353735142158710517027847060391408375684966787950591502414865711426695868769393665627219712328116592645288191207499442430555203216773141667034472650415128057942479263698009326219653606989885412096706497050748997906980890756795524265644947479614484912455474382261181703581117819043991769169341088179305045011013958356353487041650339739954930006710035623668665343313704715884406567542172826646343723920156871881957215806741524860678653427967626655829066002124888470576452271090239885373207736843547499948134064187184227921249943720615521974611402508769332208097144784988445115310451978830081054099368204882278062696029697738302359041000174242312993377846740953161324814081381102080667002262201384191889372741343347542065338559277837111839536168589575612381564765002924948747056441231241540249127511584021444992821038722065064606354992114168112920079119851273673396375723934111562106999771936734044257152122336732049621087288647505222197061246728790947461957253199081515464208609718841075436808439803224651363340672422813585328868686470096334500387864708040093088007338175520157141727182597530111313604617021758965051015004430571275492064579020045969262642940585342291893193814996679404440327754714491729148031583509708810652321263692009364187154328522606544061510856145346809115212352840354535241952781711140923664709085185838492468677835835514181985194277034010092184332118450162181092385638423627179723776824676136722848108231216996682888964770673381625653426425205932437877485775397105296489609911465235303676334511911860907640525781332036531491394415061168873193463228476533561620078848930315323382379337320766428989964676915460615107034011517277490364392705619715168050117152)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51628990708809033447707591146697362438726864825456062899332207,232516745797900957831204434723456530084740303518457995031013952905524554933369,499301269460948690666628218,127827189572655176142103374582510319737531178842693401846666650962725125085289422028317839,479160777402877334834305760142925125788820,3783299521305122719464814519446,85080896194686101006411829217623581849,305895129976414305964139674,422944691886563602003620624791352225659233608440782354367967569051,422944692401497071703845696263444504755823549313307546036382639263,33059303885329165886627,18499657307960841639601579058701477,51628990822558802810286496908818988559968525802697879674856616,298638475717465376837379248,304684728399063642671588530,51628990819557608618153663436720731114009776023337074628142260,1222349412990264306937209516420208804250730347446756265814095877693057220170909073249598874809,23041728536385499426359923345761466,23041728526713354999686539709654203,6302367049980142602908862995579804044172021797107897640322,422944693235273421523048233394409943116258014776019298128971605399,159656362792518642890684110758472105783939913609090266357100404065595944339940533909497261,17243276466646203904812392223173501265921870904478807931125535777655756693944213349810,422944693235174645569290802076832488919831976161866663484831212985,51628990873434405110557210901015225747440070005927826431059388,1047160336979191202956110885067564975818824643468627597123917399310308550333496096839208576463,719028335979911256157503136447814384395268283183409880425314723300834532382583171497496158508785653949912,575683852261538519515502849677315739207210066682751438351528365209337615437550195384561903744891256317413,719028335979846055091674034168353029027166994022488089237346247600337258583589011705920926445760445982187,217312980100172913096659504127787930564779974705276904281879575973953402179235533171961449878138507591171292566045561651540338175]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1780301713753194103468943024408344652642504807948025018515344027030120434731374186694901387855685938027344522765287504505829084251992871332801157391383165574240788231278399624008527674006372559359357437351230268596302819759470452175824820550791576997761956606798283042692304223090327918419324555595033853789392327363018298581459900913059178317420691366553843046848333924428759848669560547425172747361989192771894496828621585765780509854877676220207662043184380748037429589500302007787044738571425658979150738973054271981322374259608366239319860246295677498391607225741228090475699531408547890039663851866422944860939908351763771317561028310646148739033634589820187052363478531683114922732361594532664875751233665204105496101873422457835581215839496435305630058656412663092313274931769843978849136192043482885903067965659101661308690491186602661619651472639568098419212682206235847834628391851811047273269883892881946122440347663573662229502400930842913334537028786080472549327944068529390095097388436525864543304623316365835985768757618344179494611386880754108440070226788388767034327692056264423581835743857552966097434278453780212397917550412705739669224283189538166446249327344354820428994124493427189005155464820831223839553662004652716388497962039123886695014725420496812457150254571509091472575748404104802868738680236987025446724847973313237513009343156718731386284551163117299279541541847484490192670187173496353464371822748278275391718134473503984410802932104530493354172395435885669689498645643299294366202533165521630250617157153477188826887227298068309717041845177288829405605524280749015696315904526944112488600789164215488696637664393832784727560241664477260226981188337396299805576153676303441644155586077327587389096490228750674015837592566828022204153424368361365260128137181815014710732244315918673821789552641249942622368285772580951914162038563642334275676103376190921836150052009843868951430517818488173009917972308735139900335846042082612876071784084691255411407208440515047124542860659032281661368989761862365947295062002159293109241541223228413021265664000781550949273676512593193780561447542755543502807935791166867711513263724073690937255991122003615617468872071634356766881046402117490217997014744277599918148598452591869408239389110857791635473295119968333346230906823568391228612331026107233439198808440841729124968685189920125656694583730044416691940509514236826899458518317811802663130199397095428148075244715417035333770928315773692667861636669543377271088155382468007805146331061317752737999138294973926429982305057405603168012994664290971507566810153994345450239744877830342458510941325864833874981098252654838676414665669437984705230584477112201631880837574040845391135946312799170742630680652175963610939701659440000402881632035022016649568149422316229361399916018489972997100360968159593599243469536112204005622548000)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [7009756081295323894254399398571504639746952772158472723762189770740720147610685829329529995833466567714055749,51628990708809033447707595799725613483791984429069675302659656,422944693235174645934889224320683958373249627813406242808221574732,422945496753236632372137016525345764637338179623940644045763552845,1222349412990264306937209516420209406950618566646850602284964903484380309621463590170052339299,6302367049979785763759774000597484244406522686960393168640,301056327482821820817909505,51628990834532885903344546105906763526698778763925827047302914,422944692818410697203182474402734811435806346165619846642985248515,51628990708809033447707593140539356106428676337601163706672901,3464762926379948932901491172306807202365794326340757117890895203444489,212686865177129276496447943445840832267,3464762926379948932901491261515240490781711629762962975446724196083470,28383391821025398721679740431365181454743173273229015341963240788630349685,28383391821034037043534569712784495618602705230471773774152105009563477897,8578337480533534334616460260045590225569107416575602932639172579448391023095285131956123201349527,5554171958124918361303408728480031945604456290829193838531102196541344,1904777181576552931192191394753260445315122383029938384455353996330309912852604902,13784838501517016107054660947268373660877174487101259442715265084818218125937535257653602723735544,127827189928372997959777788450033121532820589414616290376246168224076934073524347141531647]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 637728803227557182272175909609929528131016835910368588397766030604932107834225915914870196260420575850289993380601934757186113482736993180392609363776812697507006147208663591963546933935464150183362988371231653232629146423098395464246792010952687897663639561987368941402592193088361037203927206356588979981373410613700004402839743153843319790397983044649431677472648427654632440611103103216549966828739554907755420198994458080404584197538028106915736869559959255660737749607411416252032294673163173614982457402553470601021083458891234647575449758322579766174227555215882940668049333228934724086402003763947831811642800118803029961326171095425334936856665601707922763007743413864637598209023329247216141988993037429813775681081513237113617680358458858604377118716644284740847922446405812215526191730502935182354948534596660591161804451457814055061881084681402043491357874851001216529945513094834769020754858360621766778910896317677809347364089447559777474625802407320096947532727236800870574718694052485060925038024806340355812468931418959263583596856399818655523383902045070957583741189320899029545315040104800074654773720802837399676914657525755890399788801341519249305801080072179187545228006580890080261544461788473306835038426685384199231029045018807858463167242882369582934501163776337534291595648254125610404386354753423907796757727085166498524785775020155994952439334326515996664767784896510920533883077453572774774101569317782496594252770805081187746458449804784154289969506685080247800991719505044136731177314304753002841191667713425140881137224372699131978124080072939364999159689591980959419175259509677453441661397978543799241943192690300352000286082144540456786409736650781896227750805252418300366180563001620815478083268606022802425995096370689027481445306370410430793682801182704224436007576051894283859401758111177952221742082749184200481673539524313723998246495362781429226631379916252305101334763970795299350716132259966300711552665521279754299954888102717220859765540203341095691395513845681853116252213296300520272263429962139451778336593794638751689808065684613156488008347360359883075856425296457954206754081332677286811284317507427250640604101667930178803515559062686718660627747636523949920272179217494369723111871588577476339955455999361549601465095505352949630741163557054483159848624896162286148843840232590967609302729090499110785496658506612853026806431784121767648560477701292424037427421364044432324106889881899177990963663109274689469565711111653087114930060236554050261524603093600910659773400675678756799868444170594057475151084140018951827489248313152463940789525493340746972442708577853736626984239415001363558882615649270597520921251769378928240646575241976223479582420887137697962953004996826335518472283877973708953656963573570414583491762728548656993152450335585516844332758308953480682278825)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3464769509402514492392546439359279674138131287674277832614584108623924,1219719562930948034764309080835206035482741,29856974723799011426673701659519094,91354825628434349632812491823056163709152664922234,51629088959135331100114381899823193095446803522137896415668417,2525695108216388159634749991106,3644650234838872595242509936839,3644650234838872560057064106185,6302367029883915215784617573082109208783946169496332150988,3464769509403691544760229874595078009728875101706821769893835338328285,28383337807337300194211099265008706435558789202477098496685001686863751391,232516304045699780350669821396411554623342667893960401468099961485669696448739,232516303317707163190977325178951323027534151123187611913933140442382443489511,167502200899823163720375942702526015720,308310325320554326405720297,1904774467699542316377809004694078008881370543519708668578322525331111537147816178,422944691886563602003620603011286900794839766914366512234702481652,422944691886563602003620619342846671006178415611079681491516434685,318456628740468013333406330331639988769262024258405037101233553864508518082817,51628990822559898579675345997012629289605577207881989016692994,3783299521304600310704133351683,422944693161614859607817345315565332995903174521989482313333778692,51628990831538268513208415349267544887580746006775773644368134,422944693161614859973326559119483301070043249480444067347631614216,17526121473371511968435389931464970,232516303317707163190977325178951323049316210371244666737814508434985454971147,500954137036049498683407419134532070320402,51628990822562822698014493641885235505472916851046224692685075,301058541308287835116972308,3464762920153064008402921579663527338741436768805699012499205316847896,6302367029883915215784617573092012729098229220494571120921,769331914968525134085778063197178532569833048078461210,6302382016487302850871107865402266846784357107350664816928,422944692793815930165513244003181343577553309456566368838351759653,26861594224124881774887,6302376030178068219901770429278335455285677694744638957865,6302367029883915215784617573082109208783946169496332151082,51628990771667122966094636612778997603945571449007997568592171,28383337879748540895375562798904791908137608280632816321117163764803610928,51628990708809033447707587158688638638358087020516153261566257,51629088959135331100114381901608213539099709854649932151957810,14418959652803122247369352627489056698107545396287704501596512293571471984065127587504534835046726,232516304059194562220630503367960860138183161957701901770790894443819271366998,51628990708809033447707587156416969082175742130439942325447002,15603927260779643347865599742165647459094079422688532054135616445084398007814600829380,422944692499603726178943492842168633863596081962643176192427862508,6302367029883915215784619358102552861690278718915463784942,422944692107257927491996602331735216896317117246379362815616920054,167500902310498520961525473463497435640,3424324647866337101058459290110183497855558494734845473079351860701695]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7722400851981917719975701876063543128123592161927727914874056459998326332034168039079652197125021645659204216250190895435568294650410337415080772527430971321102011728714304468176258287379840573338932228881162807382922366224805225197984223549247015784188058706945627937895479753356657646565344977157646859764326478627618874410179791551913428275731084101795595362403011070528648770220614226871329857768364202842754096293340006064259536600880059252245973983005812383325911258424742476923384128544016981926209913111222321220200989043475709006888331142245497897338966730137140111074858749464877695923592714066469771726495565139020690764527917104758611370617719968975450110312572854920908469763917820337636154743137389084231044586412074229007217288525523063452298419793522745221798959577574230865314890857214365583104271951549070897894052349589045270578444331429287252949153033591045976756127016015857243799765060756538097606327358505639030307220489408555320854881389968767743062980146879496072383110355612862200908596637737832869625210986564233485700814710050088377060607477562331378381449503957078115312018346372378373345177303077855503938906774889615570404494797238795443926132511195739310388206663821962420426282103787177475429151152567052644135006077468147059148087527958669148174433390407401128409705715261875109449013870436165516342369264314176648719819998676279241422717263836801107553157777326029035720132411578661237298235689695903647628867686569402736605469423834326735779876250813340181269818176340749263448650821468761361978846838984976483266916562539545008286028565388080677131118991251576633567808692187488477297075413609306558332967067183719335635580165955193489506375110323715842415626789508897180432487732399266879563556413351554809701512425579759029008417601723206328680242759116282621209784708506563361777837547356962974143914621935158912570537842486182643223534854094702094728392270702765959257198600677162912438258311929532299326395200413774746810370497692954195071055318495013041244201842876213135332012183762756192620775418600918069526468535904202302043852129932947595438023243993288702745853122994698987154463687802934909877418998698504823015918822504960320241576736790211777356795475426908824874369483807299904774757573453073705637551672609221398061706275913633235509869033637946806332110829856803814066811142624416746413797234709860368985400945572020458346851812507859478795177099612034470440955506345461609079832304291377939275117213752456705372299915810886198707491118616204626584100846529386489341847334876847953840167765875436148996686642707434836582672826662871297898968034134017067745369660610958569018181204891588562874427859142868834405326993143722783413050148499877935299263935945666837615142726348060574538848055754623578674986859925858555312034023066398973500702736603751546633241242604533304558412783746859839083554672750790952304250593069803977873835806825730529382296074083764773076852747690971058503886875808393268596101151592602390439086168228710903298713256361489202768287669890)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1047160340136420964822113545015579619617157370276599502403554386037643386568063038695324691003,51628990735749258727050366495573146593788710601364662674959040,127827372120306838305714993087820984038776957561325740927034561170328911044689461471128273,28383337896203787164203655017259363453136459832131181573726687379453815507,2525678185025909010711432178436,51628990708809033447707595798995417000902622775075204448037827,289508606431097825859121673620984956783687057999466295152233831957042456996808,3464769509403127571427741354596093775049121709673282787998100974644174,1312283016037577169289314436146562436180947,2592647119902614032813514958085822830148955878016738580569198556803200277590928947648648742378418025886049589850446539763,127827372120277887522572315714768928084077501129879638020650814751203310625356971047169014,5138012583123208982211967911749755335806945952646920119987729930911440774919999170784517197632897113389673471]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 55627148867343626045325944793412146326729848888059931041205993731406273499759555850668369879449760958984919713553096670070939216982142722521913539493817389982536345817789887366154206868204470291551246349595184498260945747695885256661209537961939597313018945132039247700692617884142678028333844764657235530912157323146065015108185361048685651171284668992540186461597139454658660433926552424894508130806327529026619880409912673528321626041072942430897925312917924601858394115112647096113442196134812396506868782867420116021624512763032121441435208887236988256176045497915077022001994860607237435635238463327788138882704658825831850155675254606832067954963802704981305112375465335502690394850815962209297093371828295315133966462396493545396392209447141089747260880497305778392789714296813499941026465561338168213331646327225770946556930591091635663534433100418571930620025596552891887114824647643821387663878134662521115390041883054229500550700780188523384575944426042398348901571110962596950867092925663409011867531581678485168013458211286050184363992034303513051344207286988410421905519927439649077981539944732335752371881444542695190844771262115079576395780868297991952077359820452160749686932787491132202862732542022447267346534821696502782171107299789176673663292033471873411228642831195440286182671702898773760591819953319441411024902622280128301106272063436778090277591375918122440891889185360658728646551842745719965024297007371727000827098374485971170050332664651499768710397865642503167308344781588117396962736947582772884931189790493370185695760210948773258873803123962231779427426583051347550969135321743577449622502935193657984984297346260847454425891514085954543270152953546942022922516677760662009852795895720117307913943512471192023534364150372805293887824848231486607925661757610442903029054373257209541806619037132276413251467833680041079436852448059249139616580160561809612149424263088393585037962970271148519101815970138454399527222642609507382067544636118441622082817032471510560675109502956467215065180058075330752538019042020729155194688367974448355045327182960556936430794741395904793729316822045794112157235275837469103079937132308796969529159598058836150067876033681354506307542217972052809115620493019560140479357261901536329988983690594723402693514403208297817503055214086383449354626385837119964706921774304943707948470583771897927364966362459389495250209701951927026014934766122525061022316792629073658176384872759456833842742843060560957623813707730169837222067536648915031972600962398517833253514058595687500877487002678915402762177456074723471913377980540411202368237473266053316696192756363222026400438651823636198298510855152932385896707924966765224734495342243180959908361073419688552202499598718606267407456158271889647143984287824144822776201747772851320668276)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [289508606431150483009414832521763899433399081320675531305701210512961110453323,6302367029883915215784618627807022679928588956875046694399]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 443627251862174422849541114044269394658479044814791748613768293355191142424067206866442436930637795009405562021194961533534985541791649058716561962936167865018824497534905843809537053247419514750648881776691751124328393104709849728846331931422814720029770106967741803325141758247931617318741809942432966183487559076647160496756264482231140345647219657672322336924542318288543874329251485257879841027592129784870976551540942723377115780626327198704962628620649094150131796545169981298393033363124338127706406317122566115496535262165400420587444436376127813709234598594533502660620389113482139654241258814932124209253482185642384034379009560289744264233180154212901368803489606735888559268273089849327110765809148273732981803500434396469468979719158938119011912326518832951397277573373667992791019976408503464126026842215782078911039382060490906280698071519444529346305401016137792586728825833779914014593057152156996922539112058365598874712064580509056691321261849142557849333425002055508424639683500102315383249508848969207763370092639149032010245565826739403619610246600985682364581591988618955915645607721494924015601556040908754903613503127933108804043991622492005591682789845562684093756945136232088358669634267186118047334281839246001451159292626422552926607115423702113211942630952265164210368267846443228384360777049815178489964685848047665218120688058942525138650754884863552512465477560170921028664553316411914145230040297105337698834528261048992061535890170445885946511960821190112217907700778824147634441690433607819421775250094105692216122057590201532207861236817898443481203199645298757546737034292689657392393710545935999680256685591346713414578935628256098756625225609579032583688068653772512703254490922502749833687902779257012628458258883056517500654500682058545023180303580983669900845212355467968745369459892410060291546135987276658918416407567065090173213101411810609073053234301947911672649354958507413576006950255983085436175128305563046508590090156196651538417174808537677641950642117123941929980394306668121941955043419245857233811392455165828151431780423414211460056028664700371416146672329202099293253841533192367963421208477976948428656368927899070693377112194904486782886108954810934992212405670438968327828578336836526552282962289899591778735945248085452279600095465611030587195265245470602564008173908212393717110194010622622888656989533884831983487593808896016675550176669126926962438260399444386722021953029103964795862893951627167884641187249122049619070416089362855955913398860928453335429810103703815619452825679033732107504166659665068764362108415809179022267992366520841451828319081549818539446653405058501440126838028662697162927013652118485656677657660829366995792583346247269277190938455393632700294311744410192)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [769331912827626369114333328589724448233391160101351216,769333376871575878562247483429654177760523211118653235,37487819466748268162868,203116214722944002122067766,769331914299502778129859368951106984534497390974906172,769331912827626369114333199805274145039517182008930162,1219692976423306938193163546819036495785896,6302367029883915226674319956830606943973424820471945146361,51629113488064277635463823770705654580807405514051313483034618,3464769509402514492392546439359296289731507152621560243161535913832447]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 903654587501702052859558081281713485966675352360168347059274885126761434914444792151165768692712997186011893888603843355695515766151489824317916654016702140960797725841045298873807043833761471392078760430001713997828641337790510529422061484626785718569340138808892453635821849156001091563570503738973289930124850861844332338400738902614953658048796616544595296567591656832599199442293441629174394424445178683964160913607325730136979437297497081447105481306720754774738295681732435310641131374602141113679529803802770824710427537603307365314090929491366489163435714285262491374303611531309398749123638568167512690003756678359375139671453328891679323638779651806891630273363799775789043746735611943897108222848045556377607757446980567907147704613513976327244149000328877623523664271681560851588837956441352571135048155405909133172658766502097204686919343020765163834470216495260208282182887390711734907893632619514675703412160645577942652554448407534619374046968887740157392677771809915400619236673830558610824121197366095413987111602644632411192260751156088836220030272254232620584365255526341538506236016793365922324671085742316468171629312221466316485600574950469547142029050234534953001367278179720314628861511188694374409297208814026166905401761377663314802076589225719204809449413150481202106983758976310547597306736700693584061422242369326273663024254234292767496858349545953884998534673189441947958327901449826727215521513095620839562597571412897628392530816202312008855966727713964619621015764353274469172418593497114041961972251107574615329767672261497288875366746470831868191785596292552794334549969645820351556975243448907298893015603867589454292495942810895564050666185420201150028608480753371512808669878298989721066229463535396275275068107953647557969846159060109092309722447079549525268191228927238017725861285307483331697943589479642614796907568964035851499122738783657128217386202129006768219319339685430831821493924178057542351969412049232441518278732044459876445894112599032581086222543340948517103391035241875430485646129200206844069435683079543250990783688532250753295426483034561018106034749575766410207650559469887052487269801865558899068093145820918981238765742239214594552336294374076315717568234558799740102133463775358375995538861743030488944898918929850855552882387475120428931221976351478713049316221245343865160502091345160996024693398696391231007901826082641034899933750930639721823851127681484040168441586295898231763812265856060199479746954872757682309519591968171816363654612089345331616426033510472055695646452063358013157232405435415640963794986829843529193952784265108886034633398931096273755232933052758916803181399477823046863348921031313235172466814300643155937358122237331935702351905491611942094397386507107628937104697644871888027001361887414462941089075399841272297140987275077466910483450781438487354278442)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93912587015091109511027001929354754033144187236399]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 48 s16 12288 (Replay.Compact.unpack 48 12288 185736211757398509031359724450180995128560555475806874877509091157684032460235828929242786389007948419163399808296739341083437495131106819230828995343500347332292616828835604776835991836191503327883919230635176997576801058547551164398948821956661516945981139107817)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804171798923630371074475710243709855227319643326704101722775725447053312 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12335
  rw [show get s17 12335 = 232488804171798923630371074475710243709855227319643326704101722775725447053312 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (232488804171798923630371074475710243709855227319643326704101722775725447053312 : Nat).testBit i → i=29 ∨ i=40 ∨ i=65 ∨ i=120 ∨ i=124 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=192 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804171798923630371074475710243709855227319643326704101722775725447053312 : Nat) < 2^k := lt_of_lt_of_le (show (232488804171798923630371074475710243709855227319643326704101722775725447053312 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804171798923630371074475710243709855227319643326704101722775725447053312 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=65 ∨ i.val=120 ∨ i.val=124 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=192 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
