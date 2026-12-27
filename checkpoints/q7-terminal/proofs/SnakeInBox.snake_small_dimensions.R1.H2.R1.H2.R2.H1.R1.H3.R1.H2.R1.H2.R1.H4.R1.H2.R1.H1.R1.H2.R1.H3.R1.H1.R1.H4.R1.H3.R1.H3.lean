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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348900355)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42334217674757) (leaf 42334217805837)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 81605370723237347941498886))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))) (.fork (.fork (leaf 44533509398541) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 88520417992845)))))) (.fork (.fork (.fork (.fork (leaf 88520417992841) (leaf 97317584773263)) (.fork (leaf 97316510998665) (leaf 97317584773257))) (.fork (.fork (leaf 114910844559497) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 85222285795459)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 99516071190675)) (.fork (leaf 117108257235091) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 47832447000599))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301523) (leaf 118207768879251))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462601)) (.fork (leaf 119307280507017) (leaf 88520954912905))) (.fork (.fork (leaf 119307280490633) (leaf 119307817394313)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771)))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 120407194820755)))))) (.fork (.fork (.fork (.fork (leaf 6862900449933387776138) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 18143888236557))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52229017165847) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606352326811) (leaf 122606352326799)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122608365609119) (leaf 122608365592731)) (.fork (leaf 122608365592727) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 35736342749213) (.fork (leaf 53328528793629) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784)))) (.fork (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563))) (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 55528357404707))))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 95119098552483) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))) (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 8412490009117514285188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 96218610196643) (leaf 127004935774371)))) (.fork (.fork (leaf 127005338443943) (leaf 127005338427555)) (.fork (leaf 6715398561535624495238) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8486322024707295297670) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 128104447402121))) (.fork (.fork (leaf 128104984289445) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 32438613270563)))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)))))) (.fork (.fork (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204361715875) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (.fork (leaf 26941055131685) (leaf 26941055131661))))) (.fork (.fork (.fork (leaf 59926672416811) (leaf 24741897609229)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130304812884139)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915728511141) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 130304812916909))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130304812884109) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))))) (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 26941189349415) (leaf 61026184060971)) (.fork (leaf 61026184060967) (.fork (leaf 61026049810471) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 131403519221931))) (.fork (.fork (leaf 105015240155303) (leaf 131403519221927)) (.fork (leaf 105015240155279) (.fork (leaf 105015105904807) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 131403384971431) (leaf 105015105904783)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 62126769446929) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030849681)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 132503030800529) (leaf 8855301943827497320592)))))) (.fork (.fork (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 1482805) (leaf 103915996995733)) (.fork (leaf 99517816152213) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 94300641405253634983526424) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (.fork (leaf 34638576050203) (leaf 94902964506261946789871642)))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026797)) (.fork (leaf 35738222026781) (leaf 68723839311931))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 139100905971885) (leaf 9298023808194401632412)))) (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591))))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216672815) (leaf 69823216672799)))) (.fork (.fork (leaf 69823216607263) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (.fork (leaf 9371810785588751548574) (leaf 35738356228145)))))) (.fork (.fork (.fork (.fork (leaf 35737953509409) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (.fork (leaf 1613893) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 6912925767)) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))))) (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703)))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57729796874311) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 7181279307) (leaf 6107521035)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 59928820162635) (.fork (leaf 44535388921869) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (.fork (leaf 130306155323595) (leaf 114912724082829)))))) (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 44535523139655))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 53331750395977) (leaf 62128917192781)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 101553901283135817486237712)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 1728595)))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 119311307530389) (.fork (leaf 117112149942421) (leaf 121510599237829)))) (.fork (.fork (leaf 119311307415701) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 48934106587207)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 52232641372183) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603545) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 123709622509781) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 8265118743802991411352) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 51133398294557) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195679)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))) (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))))) (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)) (.fork (leaf 141302345490649) (leaf 141302345490641))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (.fork (leaf 8302034753247350751392) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 59930162520133)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 128108474425541) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 57731273252903)))) (.fork (.fork (leaf 61029808365639) (leaf 65428391780423)) (.fork (leaf 61029808136231) (.fork (leaf 128108608643271) (leaf 131407277777095)))))) (.fork (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 108807751488355205487591464) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 8855486620552901755048) (leaf 59930564976683))))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 138004481532075) (leaf 9224444023324234498218)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438291503)))))) (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))))) (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946225) (.fork (leaf 70926084202545) (leaf 62129722695729)))) (.fork (.fork (leaf 62129722499121) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192107185)) (.fork (leaf 141303419363561) (leaf 141303419347177))) (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 141303419314385) (.fork (leaf 141303419314353) (leaf 8892402629997261095088))))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))))) (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956299961)))) (.fork (.fork (leaf 141303956283625) (leaf 141303956185305)) (.fork (leaf 141303956185273) (.fork (leaf 141303956054201) (leaf 9187586568371679461560)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 141304224768189) (leaf 141304224653533)) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (.fork (leaf 141304358985967) (leaf 141304358985951)))) (.fork (.fork (leaf 141304358953199) (leaf 141304358887647)) (.fork (leaf 141304358756543) (.fork (leaf 9408965512754617893054) (leaf 2105473)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 141304359002361)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304224751857)))) (.fork (.fork (leaf 141304224751841) (leaf 141303956250849)) (.fork (leaf 9482770506746634698944) (.fork (leaf 3162371) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178761)) (.fork (leaf 3195149) (.fork (leaf 3326221) (leaf 3244303)))) (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3358995) (.fork (leaf 3195157) (leaf 3211543)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3424537))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3359007))))) (.fork (.fork (.fork (leaf 3408159) (leaf 3522847)) (.fork (leaf 3178789) (.fork (leaf 3211559) (leaf 3227943)))) (.fork (.fork (leaf 3326247) (leaf 3195179)) (.fork (leaf 3244331) (.fork (leaf 3309867) (leaf 3326251)))))) (.fork (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3457325) (leaf 3359023))) (.fork (.fork (leaf 3408175) (leaf 3440943)) (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3359031))))) (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3326265) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (leaf 3440955) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))))) (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (leaf 3342667) (leaf 3457357)) (.fork (leaf 3490125) (.fork (leaf 3260753) (leaf 3391829)))))) (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3211609))) (.fork (.fork (leaf 3539291) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3293535))))) (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3178857)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309929) (leaf 3457387)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241))))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3424627) (.fork (leaf 3252619) (leaf 3449251)))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))))) (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327))))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 1138823)))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12482723847))))) (.fork (.fork (.fork (leaf 12483354682) (leaf 1695751)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871)))))) (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12482723851) (leaf 12483387450)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695755) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 102264245534736)))))) (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 139647641436176)) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 102264782405656) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 139648178307096)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 100066161770526))) (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 100066832859176) (leaf 102265856147496)) (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576)))))) (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 139649252048936))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 102266124582956) (.fork (leaf 13892943916) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 139649520484396) (leaf 100067235512366)))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 139649654702126) (leaf 102266795671606))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966))))) (.fork (.fork (.fork (leaf 131953610063926) (leaf 139650191573046)) (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146)))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (.fork (leaf 139650460008506) (leaf 14227767375)))))) (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 17046683727) (leaf 17047347326))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (leaf 131956428636256) (leaf 139653010145376)) (.fork (leaf 131956697071716) (.fork (leaf 139653278580836) (leaf 139654083887216)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 0 [5, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 23] (by decide)),(m.upC 7 1 [3, 15, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 10, 46] (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [24, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.upC 31 0 [30, 27, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [53, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 9 1 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 27 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩,⟨(m.bitC 37 4 (by decide)),⟨(m.bitC 39 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 43 1 (by decide))⟩⟩,⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395605507,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,81366276542480,46182978195473,81367350284306,151736094461971,81369497767956,151738241945621,310099059052566,327691245096983,362875617185816,433244361363481,327692318838810,362876690927643,433245435105308,362878838411293,433247582588958,433251877556255,59379265671202,59379802542115,332092513292324,340888606314533,393665164447782,464033908625447,340889143185448,464034445496361,393666775060522,85771840229419,94567933251628,94568470122541,367281180872750,376077273894959,499222576205872,393671070552113,499224186818610,19596021811,27651706932,23354118197,27649085494,55572729912,57720213561,62015180858,53959954491,57720410172,62015377469,62015639614,57718050879,62013018176,230917039886402,230919187501123,230917037920324,459649822396485,477242008440902,512426380529735,442056560644168,477244156055625,512428528144458,459649820430411,512430675628108,477242006474829,512426378563662,28725121103,24427991120,398961164933269543421546578,55572861011,58794086484,63089053781,55033827414,58794152023,63089119320,63089512537,63086891098,34536232497912903700572,239715280654429,178141553659998,169343313154143,239718501879904,459650896138337,521224621297762,459650894303331,486039175204964,521223547293797,450852653797478,521227842523239,486039173369960,521223545458793,21745864811,25503961197,29798928495,21206896753,56109797491,59867893877,64162861175,55570829433,32174977212080062009466,195736426352763,208931102888060,195736424386685,208930563919998,490440443531391,477245765030016,490439904563329,543216462696578,208932176760963,204533591281796,208931637792901,490441517404294,486042933760135,486042931925128,490440978436233,481642737930378,552013629591691,34536448719079703908492,244119770468493,230925091967118,244119233466511,261713567125648,244119231500433,512434434576530,525629111111827,512434432610452,525628574109845,543222907768982,525628572143767,543220758188184,239722258862233,244120305373338,525630184984731,552018464051356,521231599505565,525629647851678,525629646016671,516831405510816,552017925083297,31947657378,33021399203,31410196644,31409672357,31408623782,33021464743,31947067560,31946543273,31945494698,33020809387,33020285100,33019236525,26577834158,26576785583,22281818288,66311590066,67385331891,65774129332,65773605045,65772556470,67385397431,66311000248,66310475961,66309427386,67384742075,67384217788,67383169213,60941766846,60940718271,56645750976,302267762492004626020765889,274909317206210,274909316681923,274909315633348,257312835670213,556419732115654,547622564827335,547622564303048,547622563254473,556418657325258,556418656276683,538822176313548,538822175264973,538817880297678,279307900653775,279307900129488,279307899080913,261711418069202,261707123101907,560817778692308,547623101763797,547623101239510,560817241297111,279309511921881,274910926442714,279308974526683,279308974002396,279308972953821,270508584964318,270504289997023,556420268658912,560818315170017,560818314645730,379611858025047785011482852,25962752060549764298613802255945958,25962752060549764190503218990452968,33946116849130403926251,35421892403824187412718,2416744297419774144179768430831,162181069680248262223061613017412342005,25962752021863400147132925538177270,25962752079892577304352679485509881,27451673835331179581692,295005647204103767823323391,218841991844292096164040964,25962752021863695240977312612389125,311907879299243541086212359,23909610725211147211016,2416152842,4026765580,6174249229,10469216526,36780085520,38390698258,40538181908,44833149206,3490025752,4026896666,7248122140,11543089438,37853958432,38390829346,41612054820,45907022118,129757137703207,120959970414888,120959969890601,129756063437098,129756062912811,398071264547116,398071264022829,33650680691584670011694,31289353326164871090479,33650536567599693697328,33650680682787769553201,394124871286943072905269554,33945864629959086248243,191337842970932,200133935993141,186939257491766,472847183614263,481643276636472,468448598135097,481643813507386,472846644646203,481642737668412,235322603573565,222127925072190,508035851194687,516831944216896,503637265715521,516832481087810,508035312226627,516831405248836,25962752060549764262585005237047622,25962752079897299832976133247766856,229719520423821942130184521,2476167837747515523381427867978,110874169675,86178107724,26714110299565811962190,220047817025446136090661199,37635807919851809476945,379619974628471217820340563,257527913381994995692802389,2079954478262363281442927645014,3109892780192054758674024436055,111947911513,102821106010,110876397915,20203726429766389912307142815322465,295012141304800008190693730,114094936419,4209126706414113260082641113444,29856974723800339790458176694391141,28558900489821163078034899138744678,461828554846805744978694504,473913975381508598435877225,2476177510334555939557612818794,494455678061052546466845036,2525699944067294602927847313773,2297839181240535331792960917870,23041778044314926414897535674814832,2367220645020199975997378335089,295012731600610359648588147,273243506387217992029409652,2060145022143449308805405741429,2476152119350389026202514690422,2139382855178826834701491671415,2476177510334592010144664064376,116241895801,102822875514,116243075454,301056917940763964056211840,20852783344124462227777016631529857,2416744296976998214624686018947,5709682305685905030576451060872606052309700996,291385511383846930658562438,36750364204313750999432,461828554846805749273661834,278084965896596592349352332,19797493857452180194914308276294030,19797493857452180284986300823703953,31288614639056880046483,3268312835528038054057002471829,20203726420095426365493659035701657,126291426936989628764777006963582243228,84567363998,30830500685095895032031022117589409,102284235170,110874038691,301057360662582140735721893,30550979072081988686248,26123706470962144219562,1709784646780773366659653855012440492937644,102284431789,3773395991840173693419877044654,696981374102783336584288512231770890441135,113021522352,2466273990020326973536880857522,110337495475,3119763651097492908273139454388,696979375635865440794415236090395668844981,83086161844304760700203810415336296888,478750269027835068952154553,102285480379,3819501137640591805,2198811231504886504404969623999,113022505408,27747218134252147839426,20203548093857361500525246817014214,2466236504464184582819367489992,105505984969,36750364151517326021066,470277161668759962972721611,67797605706495997883648211980384342479,301058836672367999631790544,3070244840157428127491185906129,680645826161727554313344698854611398824404,83086648552810605844948581005076337110,85080896402656397139494066357909393882,102823268827,111948763612,301056475002715806500065758,102286004706,3773395998924588214412358717923,37192671763905632932325,111950074342,3793203041324257920268678074856,2525686644997600917302305559017,3783299521305122734857978089962,2139382855178826834700954407403,3525801946881099906468214346220,284130628156466261864092141,3525797111177821447951515521518,193449531919818659144962543,4169529558678970041954773570033,114095002098,1881880445346907620353327534579,1733320387077744279796490441205,34536232493505190302199,2466248593722380715915632447992,297430878405763610013012473,3169281252668854067275066937850,10304078169458791172989369094705659,1733320387077744297390018793980,696981374102783336584288512231770889916926,696981373615767788967665741560503438676479]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1901462934678891312071932620730930082166086949914545676401433304898920896546273520329533636094256217823671985264367503460856102882454459813710058300500150310603883214884672117292662704638701563407440690943722634132841829081043632491829947075514719717451247164873999793119145612066001705310103929267679751511911506967249675256999353090044700774056294224376431811983277320969930713339342571807957478570532091022933160089023033715558084359593924075438505127207592062149601243261641381900030745909471423813374415661625853339059009806470687694361088467711879760556328758480319847205192418880612294282028841923824658867004716682775904868646418739612723358497400702075113541129633131216858209057047272787769532754801182080142749932924622428503187418309830474781322138536776845509691242428081979422871693419198530159631447208962854723624110815616612540931207229282358143214672942106545823871338706566745773484009980652710812659082442043861139369850226923117013500832097817037611817474457663082466085660599837833628759751883569359276902941220718669025669204493040986532506375217098489698735180141832573372944112542583924544243537683747898931274800365287741350275334269488729447694768185550561440097728446508717491529531761625827550591370930417918094797831109181167198938358222953405530974407355421331542942986427785486194621808333569727867355583037856773817721986343926025268539964692896458086304383887720137715165754739466217729356017488664239998431606291083746626215840721331403066301615453655400000609403108138489751910947683431308656017491387976371929874897065354115382325600014342449049878659635692037696671425346580600175354474134389895766122331513528623580376212065116896153187151061874775680662837541795022997386932784012800155331285644158430354301080079877946959660738492421489322934206975494358217160313836342129835864097497721219782231014925959831324951308094759103900532298742920508942237788588001650972087709552064983185593543439541804391486862185505531904881729902014404103356283840892752613975745077449063305747051989182094695828638485366815001881750884405375105953142525059969157684632988709888148092651513792482558327081131655972979688422838716097843344635737938833739061651349376951227473406809074871366787165210131054315573723030501550236770993397691179526862270993739666285110024435119835791269749672312157016773386659951511737703976940164300353087589853908661052150603252458683666308941998427733599664445315293810253757416265878626933641101453453608388113314482698563687801628957501273726140038958475532284204390558637601991145769680014612083250849892280757755273600047710646838917352920167345299884525237163365756623187867395170953291571276778227242041216220921857396337905793821688483348652954569291485378018804276506737527137815282674662146734657989402182033520806010124308588131136139190048553106465317385764320857063944529833180042778206862184931225517458029436911470178073153848261788922854589404926446328385858347425735102536533174096956038546274123608236075801785049879550785911449161392900234393726671156160739053505809147586880263513478000301319831481500776519221455130355817563137669525374463694346049001836485599266338623536997480329625207571034240347287927799627712329931829876386214454227693646520762750839334450252244559803925998705245571873517073460892596926822165665645686846127198363942793846971390013497849982519795232227311169800002501574465237134792096951897286310151182963039436904137915873172431806928112241501568137421975826059784343150278232881865679864977451633881817794678742054476415348400947939942506243565712225330702631426116627981971476322314481643722629880900057527630288260154583703624043212595497394789256144386113182710574834592504380155643120505534134349624855034437167385051199232401693165896232903606825292584714275071246028877286268964932612566874627704273153236030883492899035245222178558835677676500070156142944211195973698256521460722265901570965667987530351231808013412843789407730122665782313321098812073201837192433862607286216778235373115637994023705159199653181445740671206335558662279929635428123575319598936327298819850901809791129465064123718552196392117874428782683278983707266874172970475154677998544221966139572697342412834920282115310015499504928221342470081842119960059289445551925825777727702348772802482009833171642474395409485432100577286087223589956269171032461791777477323357166084350028166211829762)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [301056916553430933890142721,35421784130496019599875,37487819466751489380869,307100217846256132972483079,25962752060549764298607202233389577,24339961175909654795021939850646027,25475914766626949163754738743677453,25151356598886822673028004585443854,244588337076039802588686110225809773073,30830530399284500837764638853992979,3109780340941191454815375233556,25151356598886822673028006196384278,1742383304118481565179821715909416628163107,30551159007139205976612,86177976869,301058836456188620449813033,3773395991840173693417729036842,70456386216624323759461067773664432686,23041728506159402222755218484400687,111946928688,86177124913,115170382386,2050233037134693367833318298167,461828554846790351815905849,33650536567599693861435,37931064005982096986684,30992789678531565876414272769593917,30830530399284500837729454481379902,30830520495764186554687255288386111,250273620774712451441103431,285332469561573088397005384,479948568225676996370371146,4288379048182891887777912721995,70452816175774495827795735522111001166,479958604479581744309408336,400169500385016218778800721,70457359891139638563532955323616924244,110873776725,1143519817813162639794622500962392465819649270565016158,2198831785457104699064819880545,696982703006230821012279327862065770959458,1709716200788819072073887194270859068346984,25475914766627096899847914417197673,696982703574227489305465605738508566008426,30830530399284500837764636974944876,301058836672297609680687725,114097164910,115168154223,272038859977999495234589298,195868859424670205243167347,227305210955793596409877108,27585315141253940271372237661835894,276871759909884336914338424,276870283918123871910335097,250275096676392127540925053,10884026937242761637922524110022767670521369217,116242879106,30830530399284500837764638585557635,28558900523671824005096054492926596,3763492480676610742045980365445,3783299521305122776637540635274,3783299521305122741453168022155,102283252364,3773352469772257303686535320205,115169989262,227304030220057687430107792,295009779797257605868327569,28558900509164714133691707108659858,25475914764209097614608468057952916,16795697236111733224310114855850650,23041728506161468258095874416710299,84566577820,85080734083956028483959120700346536606,295011403236850093464883871,25962752021863695313052498836361888,3179172683282165060019737006753,16795568475838766425506169052107429,301058098658470069819183784,253892933046530587658666959617190630057,102821302955,3793203032468739777818262508204,696979375635865440794415236090395400508078,2050237874164552062214156587700,3729389543346770613,89162127092199143633015707725931961491289972871878,3783299521305122770042350047943,2080014525801965732134944946546010033033928,28383378341055078277804444961665115468692189924039197993864332826395972450,250273177998602546657006435,11240904180010569703687007873696965828408906615,4288379048182891887775764714362,30911659965154702896478035426972540,28383378341055078277813425889271180700378315265996047905570202615387427796,301058541308290038167606229,3763492480381408725488492254166,2466271570988042082564615312343,31289353326164871648216,32027223089113253712857,2466226832615140017180278952940,1047161832409701828751512488796225664951486815145667649117641495485954695097361471078738596863]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4284492565541823990291799122818224606113255792660789992390934696718442272014762267681923383725024664999488402328683643372604607706725807019713740535281648345347693408807413014029380867535064579879472478088525174228914078669572905019952872661621568050949709446379228159840512069043833402336574403397065493949699619790943132251885966248335253556663499127787656959968844921995758917297232519215978617828101411220492190846366969939717577337403464126499767288107593217431435481084436345600500597977003724857111072682649261970691340073814692049862049119630002215702479584220567197611952000543774574869830186101461787273383457433678867839118822740835727583435396263613818527544805591383512931718531316383899686662568069211462389004343421597524933082651437531721410936470130789770285366723214877791220569284927855709631365019935647741959902761184142158288673445838567307452692248323858591492400578928972974458802205639945424864361785475796375370290607061487105094588231215785783213193214878559731429739141359240451366164012420495531147737461848520983139199103423285096241803149216587824321119782192124075906334961381377901571205377623907881662039338636564343732432387238348424062330079033668437976094800861217317589781789309026479471618748419599181355273460553897057173665230070083849886885923442170068735179999394257081489543875317889652834019248041833561745012593112339010746254667292904404546087130637054856880706950633933965277129083930315968979964256099344761235104831453362665008953231350143382668126792712247357431204177224793118567498432947185061946672053364272241038878411543640076358478247106428021651247839658647271742370099666789944525380222259911638373302603204078381728124888358225499682330306170788633435813274822154201718725931903562889320293676070761451736428770743157769353259378588585057854768450919213054215920178354036331428611900535129339523864965162170243347177911867231625034615757602689391063639318557215411093173908047414612039429803415608443780460460869757161933896323411114695901251644034211112603297176166157082095479802925808541324461413851435438545748741819643414454322462357928802447349077726765778622645070945158861703555399853368634335179369482874369928519315399184510933130607075275239482654789248407661981010880878984499963642185163686823347082060827942021146194780964071189677693147574506503029054618254379101262413170738591898812320844179457763301464817955151766806829769102890762871284002458254499783451396477953217819661453730058496080246168821092873304136411486396716329828775923635323109460115887323358737872068209047713981928272944860873466432872265263031373279706274494008695724626496444573691924638709315297857915708839684903575982738088476564078690369433132438999979616637890738884092138805113434956897313519041013344866194057058939215833089683471672107712980244114881293996923417363293421786653459010844631762923268454883730320075109192849143732969064416681819585619520857858580365870214490778905112983477883618236112658784605749002064538011564899158610954087847586733520903490574216121524420976441541545476671441897218787531257676905346261505913068248965314992516729945241960377708630389301447888862)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3169340499331282296842927215653,25962752021863695313034906650448937,3763492480381300654490599134250,3763492480381300654491941311531,30551087140883816682584,25962752096817538850997489246409819,111947453642,3179160593728676871368181159116,162184964378319173067663356096038966495,5575850602598093892719091464805437723013584101,3763492480381408776077034001638,374776154674522877107836136,3109852885197285618142229107945,67798417171261757632956485501488141549,127895220370994013727906730510039206600894300591344,769333011496248216927973475689373499955930707056825585,20852783334452464924625881526834422,257527470516024240295744759,696982703574227483259065458010140110722297,6302367035364769401342439097369772997799786170067624826106,6302367035364769385006226947795877300037167901707590341899,114094019873,4080405121582948001594859853090,113020540195,110873253156,6302367035364769385006226947795872463447581014534145348921,3793203032468739777818263033152,6302367035364769385006226947964269786376244505360947123549,6302367035364769385006226947964286715913592521952116774255,232516303519914992525321706946665230826243646390510800592588456330947678082423,241814238730091270764696952,109799773561,94230517114,12750672006958703919874884764864225650752439817092649348069051629916968427944408072340106779956614,2080014525801965717620751525415156205393288,6302367035364769412231474838839805037553593222513382299018,461828554846790343225611659,6302367035364769385006226947934559225433395387559461164429,2416716485041508486718147040654,232516856225806298549937822654404813622114657568092763631471774337762126108098,137589783731901662199349991453471184333,6302367035364769412231474838839805037553593222513382299087,28383391821028411853139309533485231594529276530177199450125329115256886783]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9277813172405328378708817653814095043021782494231592532827630811247425297775629968875943717916029511727496363282858533996988021561383601464288787661358950115397846671877855789846402355850915457691331528267223195874268443460473492142680283265339129707440252217536525244283518052376078873845484350867655116583010570725649601050705079583505319633224688018827539040335751535841337041687217758109358307417342262130114041772785226652667437037405486182940818298081677200322227791907732516937103996845679007214373348042067897147303699512420391497247076347947872929737053757174336512177734613500827442629306886380548571956988191146057013685802647157808325503856278497741501089125236713847829855973026229237632300825178397783188375306262337192666300337358862644644951490655402874505002639088819169409457896906792017199126756314275322393843831308717320118415786484697813996051860759695054409051655216549915683434752113034982807992866158019590785842903844356852138351826961801221661712874894666768175135977122205202553935663918469046675495865095677528525624522769844775070695877975120002895502400256042860923068979551248660763393236029969372193391998878407766139066367528208252693823240080807953708242201103242651248064554334527232168453169265029541118617901770098308094297188827719949631850485224226100810797432010899884256842984962667664597782115016597938557845447465794325421299395405693895521243034699591574683058633417146734633542620883662592291375218645581610311866822214795371679119100046920651164703726098466219365844734585278567879470972640730383040538744721127146607126170207893690656486323782337881343172800702142113475232954871744354390176809215416580956940948909175847529673481464519698919760851640834668496497433215389030956169195625283468959054983312607085440768186077776195636459829712169534560698505159187490922315331572955840373724931400347039008727506611944298995875927361561154011897442281308854741539164314418919185720824546876866176333848008401482172208759894950514031892022861476507832492682561303311939452951610132259081271556550002025869171699438843670469367531281131275554290356674912264481799722803380436741516082603609042860101500702961575459124134264579050591468900857791347041278355171456509756503148828120341773689367081805931714749856513049186620060703705509418907814151391854487308349959286969099509007539510480242943221911608729250007832245794245186554049402900745259567866979438305749275489032599871541494666870930545167196335430909246833811057981757121505844199093736010661072275209657048383170606501455047972157228030003603913497447607697783871643768955597908219908541795184990641066930232292722110172510715173677410939539755154029718745874849732587637811241641695965436031885256359525950014164046610143493192671700553040338785377554785329188084135230859835139016163919511379127096018865923048481484827729258788000774551207358678014102260922823218218732261398647574993430902163242523085974167458035530335977568971095952660134471072419706808015498633953365430108138170594453664320904)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29856974723799011120428926998320752,3070233959825105641224507954808,25151356598887265412911167240443551,4080405121582948001594859329185,1355848464654430043798363842862773011486432,388074338762350189234427618,4159633293247878345022501787379,295005647150034184015812340,93912587096762200966570182856855876080366032688893,23041728506159402222755220095014654,3080149569840360739476367480575,3070273863969513885511768938243,3819512132756870916,34831632655246777521926,232516304018752999729116286999043977719260922347236913547185696994139105564426,25475944477188039748974511996180235,696981373615926283982748220930853237167885,111949289230,276877368242553078756579090,5542036717352771138978317059520384265530819623891921311517,3624823851101936661010415195934,297428516934256594264889120,696981374102783355927101626065837685217058,374784271350003903954097956,301057360662648111433389861,30830530401702795198825277953578790,3466348180898822679940456748840,3783299521305122770042350180137,70456386216624325530816945786311743277,301057951030489675896198959,696973397761173752458366480077895551162162,30992789678531565876407676504610611,14273876336319922021136514767450284205120853820,29856974723800339718409370964760383,379620269776376397172643648,33649959941898096777028,25962752021863695313034906650449733,17039707665120274029452260965649984994149537609,3783299521304906568672933287754,26043881735241000870702729293338449,85080896283817780883480220993607145298,12757158830260458133464823531191310385461139284,696982703574108634964908876707067675547477,696981374102783361978372380764608531011419,116241962881,85080734054267234404707669726008055690,11463938875852390715367033895925377370835654543,23909826915584906827665,37487134778853996599189,18287994121881360569983927318704942113350391705,127895220419994674564521869248765150071068923041690,2545476756236518946122540259228,33649779844097590302622,35420667275173707650976,26861378024972473800610,20284846164662158320711406885869477,1725642296463471030170213359362204005234672552574094945684502188595133,23909718829193849739199,696982702357035260997469952365234935011264,696982702356688631741398027796764844824513,18287994119222904578414094982601517634084050890,696981373615926245292694270235690526578635,37487062721259958671309,20284846158615905638880020959696848,34684040540910610683858,33059484033738884519892,168166733777971049906583614693181069272,253897639031031344501672564474706106329,257528946796050265823352798,3773371812585659403318149388255,1137989315717702197197987425071765377783776,23041728536384761322409794609125345,127827493566778901613196084571371450323385575260292934918038486389368991730680889938450406,23909772878986988361703,32321614270791040505833,3783299521305050712447506159594,696981373615698460698393135481845781010412,3763492480381300700669818607597,24339961183164980600127593654917102,1065607155981816017762049164301030033289613099674048499,696970071039894946381681397786508253992948,11330020051841018554609132407563051934543681531,696982703574187872805471228394173193689084,307094610216265481500694527]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8635651590625283028800295999650541614726579475807581184169281767117325963911768147773073734357558734933289905231634780965099516610346336333229251159428389347891122958791740774609476720065058893850795771549707747885785367492238475183978213935818377004968725708580269407936763959036041831958596955005671756797525791388296175400218999931799319817167934269376596535958272233171641110016945664399291103549721446103990459439066108681391866738866183254082940709276962721344756354004466888853360770619949476287355190107268439144367002883814795761017620734472700341354000626824341863545001044666281744945701403011124165140432753069775774623120539655730091272233966002259752106936910937364033643825658266328298353748726705698854887519124924749158530470945411472365634648451480160626251401855004063263789612255101127080822295853235786307003452428287135729823766561577480104279184052304118333734948943016466695472164840022637068472948331504884547098961363068713456733461457209144848386916007626249578961155664856470776918808476494240422718088207164997454046973462967811796617643794240432020596214187995779071559397679468101657849742773404146087443539354572848872255100128512393992987002796006076761611549305739969065871591457034617517182434954461331336157198965278915576446426840138889098606853319124181738456600565897893675808438679559847985710217678352659168533472669796012296171955270227374367032892748451724539163323882164038392387493008551410787468473659774898152681699155571362931568828597474608263218081700720136243865227843766989616131018189717264948325841228878827044030959284713147074729666025175892581237335826985314084402329330396949607240830776404388087717736543015808673869278221539302140733674234260180545692557944752533091900451324052003942502086083361738728131006754401944396409581445881594419578191079153096120326760646604196337755766957901234191776394140582879627040982845379329052244874337242730624133249297735696662793398236311376955960674436414150270694045453815480259832613660097052169423080585420744319473356977044504619544599677441546294506679561715653054388186355341882037873129417436229273265106932341877939778359193589669825314749131645778930107378668112881708244607724274804240246029324775702728756647666676272990437863880443769329134747319089944528301952876625660245136139712412024580234788541545193599427484811565542722658483603429304281046923810796142139520511887081705788677715623532498649257042739728866361348961867328413117621710141077906515519786291570058465470134631242478133524294765223118049652666617417690076853394652511082506046246029512525663495912035709723342412136110479843185921992684880691961548774620803303753197992163013835938633506198725023035987871819040636075392039012613202879649665760521455680585820995416992557141348826488643801142575927742484952597095713867136007428096699201772505797820101927276072643665343626465299730684555911500923547757637354688879816288934896073189046112644096793882584096592174283339278539612238480287996597712478333260573030498116665449696126532756091229993747373952220700577108386076447174551346722212869495883020735724628895303336858233947781552560637540165768133)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25962752079892577412450068075026432,285338963446067922303621308,34240472037204135483600,3793203037191682791817545259219,270826244341085788651362516,307094019379952799304161496,3773395996563116707419159271641,3763492480676610709047746140378,13827725273538252973779253443492807511320893661,301058836672403184003356894,37486702611429177891053,3763492480381246595901639006457,318456628740489409914455505935789789088971211906103409203372546374743303821760,459410703171527897864083906,162183666145628865762756640558666684868,3464762925375612649251484621850428919295289058766337654144843167734271]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 569301918396867547643486236170190111664996989773368811068745830358692620107449245682202149807601553332049695285266956676929121886512950071468558617056953054846215461096302913751385366940937206278188028352965794563206433904950331088139238422830620902448670753461611661543865622464678683069319358635307764805054037563656884481135363410236820458902798945111695098003461780013332544441067420272453166168311445791845826681380080909277220281190122641358581962753990584114494378338763705416396441540677269988701137162323663801455398704720347738168298533258089569423719929026139683483524528212236720990771447064618117541423639040221933193098836903983548194531738372004191710678842169679965635604191388904651624500423889289310331006543994536717415080316569088450330798329596495005758973950095939430394825588633999749850859994580496869080723472755942405371822462422723324907537643081258487327415059318391397582922587543405893238139548629878190366581584707912453771928737024081193437849740608698958193081570342943050804911948156675612676850534364051795390164861972010421231729277691786090768965424680417094416255822246500267780107771116317127222026681110063642825276601847136675333260284313652588510350465984848475234102123307825572401050459340702126071892633764558649480536663018981351700938490207968062082305640939983655493864514581199152796444726942014594183752263160263014092925661032473543908239984473765434689250835163920339838635177614617177723063735821571985656378302829612394452065073555301514353321996287965929576950622786992377389505945071345578872108032460253288889831795848571702692049505561878358491423327590699662682587708075718423738125817523834888544746734753105619068625749943632188420459864526451258425508913142701065648588004565072161679952775776765097693514145156546788623318572855081876742838631784704029141184407755515633160524513174416299705783807226019670603440903614200871644629171133537947251225041494647032166318956724476417021461090531440001834511220181348267362256034868307927500963845695305086020215892795512030132280464749640128790851594251509094272425845060071823198450314691576711571779220226146875780473072089545212337527039456341809341776534717688548282139068598557935412248626937300399683500899573479810892548563731388951247787050501107411130974292149372724742541169279991966277116880829933931346629180002767243648145287799364071379602312609715194919632032925153291785162922316731604694927449318655541979646453510134518939654579246921669569752811991294383217994476584250364008141592860150166566291871911222280752810236199653876693793942176659931576701379930803172861126712374397133503465918053519043434432371097519167183413617142778921989541836904162434411294999612817055206298015497438342552912575713326105760938861818964625954245138921942679162724031926505399548166578301605162813942441287150110866838785473940695397172458)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [422944693039015215973081618878226186437409587665118259186242591232,25962752021863695313052498836494849,85080896402675740690495679971961870851,680637185043761743939122031412482794527236,252572792412054589037188026212197243399,252571493743627527547370546258772761097,270826834600862953365215754,2228553225847085059686940285451,5709671416650001142840272022768066078206073356,374785156793719442012576270,51628990822559898579669901479141894274191639043760970036845071,422945697620584963889937320549925064461143116999701321132519889425,422945697620587958872346026864318438347418846588860537944331426322,422945697620635855204718465956773885893711284986039151255966620179,422945697620635855204718259061106789447305110413819283800616507925,422945697620632860222309552746713415561029380824660066988804971030,422944693063675840468699343416803730424758282006690519148844194327,6302367049980142602908198381581911587711399491467069004312,51629137999012735035944972947736561707719606775111777027791385,51628990822558802810286496244204990667512065180392238846220826,422944693063630934002855709570820656446250888117788401459843209755,422944692671309085674659563480278540374392867175334558013556955676,51628990831543750125608420218449142060843705748636120304753182,422945697620587958872346146647699603033597717350294736933814704671,422944692671267176383833860308088733162006891667443599863287028256,422944692818410696837807059625491211149869724048384970710022265377,422944693088177802881230967056109715952593186569480289202920659492,51628990822559899516333869583189845111065277481514379951118886,3763492480381408751883483224616,32174472690159508331049,30108185147923100736042,32174472685761461819947,27451601799733551110700,34535655966782998518317,33945288098829181196846,33945288098829449796143,26861594246142497987120,27451890065298370402865,34535655962384952007218,31584104809011551476275,29517529023204852636212,29517817253581004347957,31584104822205691009590,33945288085635041663543,31436639013189729229368,285340291935891636538874426,406215605132538870822869563,360275537912893099765471804,442483380261475680100227645,336094069753274360757033534,336094070185633119124134463,319167042423477278177630784,355439244338615427194231361,423142632912737698656754242,423142632894712303955417667,423138205676134613663029828,422944693235285401817567873369079376372434446655896257623206304326,285340291935918021595535943,324003336069786156507732552,1257819624170995367112986008137,3763492480381408787059264887370,3763491271455481050856539724363,3109856503562975099229216086604,10385831787687244639828752843971155,493256788495342665231178324,493257378863210619048630869,4278468278593876283036271450710,4090253029095270880087980481112,4209126711137056274081923865178,4209143638755366494641562393180,4248740792394188442878695840350,113023031903,105503955552,105504217697,105504938594,475112864947218479671548516,475123491568991181428038246,106578025063,107653667433,107654650474,484794307758040261008235116,484794898125908214825687662,108727868015,109799250544,109798922865,109798988402,109800364659,51628990834532885903344545441292765634245417194624569423338100,51628990834532885903344545441292765634244236603003852012034677,51628990834532885903344545441292765634242170567667596542253686,51628990834532885903344545441292765642708045505879563322694263,51628990834532885903344545441292765634240988895127990027262584,51628990834532885903344545441292765634243351159288313953557113,51628990834532885903344545441292765634243646307193493306382970,51628990834532885903344545441292765652379452062796596720343675,51628990834532885903344545441292765634240988895127990027131516,51628990834532885903344545441292765634242465715572775895079549,51628990834532885903344545441292765634240988895158779306220158,422944692916493401320198516255070336095546707212750171743760325247,422944692916493404243737041471406669217394935949163694222467832449,422945697620617888598377096226895744610221412779257355802086644354,422944692916493401320198516255070336075725159474348711795009002115,51628990834532885903344545441292765634240988895167575399242372,422944692916511365368109019602819933402146602709549928587568519813,422944693063660868844766886896986059473950313813479668191826188934,422944692916493401320198516255070336075734830880905628828406913672,30255578934535570725513,34682797512225863113354,4863988760683453069,4863988756925356688,6302367029883870614294221972228777411174879146755822099091,6302367029883870614294220674134741229729570554183257332374,6302367029883870614294221972208955863436477686807339637401,32470161148247404026523,301056326636048318546352797,423138205676125801732086430,1267804147680352996499180034720,2416677798529620899475105159842,35420883269812655397541,37487134778853997386412,37487135036140255419055,897986070980790432665326748704344868022670013302512308,379627944612707376683653813,422944691886560608848267398322771256194095908900354101859368999609,24795342688717003561662,291385954105665107338074815,443690829170483356947782340,51628990822558802810286496244204990680813495823110132649073349,20852822940068880010145651639884492,285340734711818994744171213,422944692376977142319017632065426266356495077395222817147315985103,2060145022143449308805405612752,2436534410725430145565474790098,3819512132756708052,25962752096817538851023880478268117,2525695107773648276458404780758,7847095608735405066651265562706317807238261199680467901143,4576066273292425945,1312287004127529658985087727291440072628955,34240472021809630517981,162184964378319165392880931968048700129,3773392364619938926575146670819,20447046011897116604632826269276901,34240327906621554662119,5709671416650001251793502589716905819424725736,220051213280179667255106281,1742414542274605278140960888175974121741037,30831778316589461103425851427265264,232516303883894018787410454179549846351688985265524998297703600207553851038449,270825064199759061132024563,3464762920354127438331764510403743205593470104716160870899399026186996,28383337892914385330932400505191936901718770682804763259189921948090931961,2525699944067294602927847086842,422944693088189780984434793223790937856063762922525862525794163452,37192960029468036307710,3070293205454462146271476521727,167502525477800362327216208234809531138,28383337876455522838431673386308519176976998889392744370997949832679561988,25962752021863400147115333083208453,26861594155954623847175,3070244848421623515705372252937,2416739461273719753907621894926,37044413121220783446799,27156778182317086841617,1904773562079710580010332686021165571109973034311277160138885033376817376291363602,287752387290192760381086483,154209028139565681923057529752102640405,1049896470536797712518548265753,162184639830051325739460439622682811165,28383337876451906590260065207464629858126991252855205058800580153612081950,2129510768264001333967905725215,422944691886560608848267387433735514724065078072366659644739722016,210375525889509088450845473,51629138004999776671676978340402941757227458772366607061523235,51628990708808668072298269720703948939140601757730269477903141,32764300128355721911079,26714110365535969745705,37635879973039207881515,291386249379750242970802988,277154422952952319775800802829289528112,2416739461273719729718365952817,2238410805652363463629657447218,388084079814264776556419891,696981373615767788967370575634328238168885,696981374102476294813105850433238800833359,14136016815658123966111096238951808495748538896338378545390378311246617439,85080896432356078487782381040131939170,696981374102476294813105850431039777577827,3109912123005168592740819737444,268409573888093128766495589,51628990822562822698014492977271237613016456228740583864048487,220045750990096677353298792,93912587216541594122730614851233972102965410044784,85080896313483610685307660606423374721,411048357058066173695499144,504135645168392620147874702,2198811229143595156785464646549,270826835087190140470205343,290175256011325970941254561,21238985380071190556659701951128663580610907887298983688227179608506010131662349850536645876891297792124824219462792303483903]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6715753716696676916973069981247516246260582022139324115108143140028654229118475472658530100496020164656819777334130405995387423293528499914445005899982861802828801604013490730041823752905773270614859890165554657280691048634226304893931959536480562399519720494499360567875069488422472114785375255939699140051794109424822498482063720447419224763276712191731301249423248591809407194734641271781781827159108684824538179792160179022822146224373341983832331800658680413965599498611627731909651542617342450831685103545892745576051211091522951954360909754748514208491890910853240650931428044783197378415433993086800363494843876105970089580871828705431229315098023678262980410326813955892567353026835560842060429393751706092065090110332716150779942379386808160484202857199437581282584885156435298676474188312161104352621540895047768777229329308841084340020599577124105754256931758212909215856134249410760437667069198998509289128562150521413640577153741579582491743349365051624109459637818228623864387137530541309824800432682620713390803388834697331489529569048034755704425144046479781626778500262212798316371001004924583858151226602955373095454557941323154454660270435049896998159001451076825633425693369374028879046985655346646508769059432905559709116248744033049299895419234318912537634067961871649320234509078276155920099291217629644219992661032882937389391773695688240213887536955553463567133603342954671642926644097855438062913870383931433642854531352695838677084722353996375068459621194386178235038101740109935394651924328744939624911275152717591312103140237644732062357654978904833456914886186628618955890389755357673430163562778926976378729509900501872265694247475964978645133443092770818039395910559403588534171479137947564538109910300518894389205217634208271535888505379541607104112448219898420634730444371312835748281914837169024252777900747968187876621737087700984944905394161016458592126064619596509001487603746172978297262904826339770805186576078767666165846452317102242240331971937164017932808929730732763180146664981143443727870663473557008866264454746922791094807896394367970798391644147205213894828612763873825656786382328532578902935760495695860830252894667389416284814217875370210636591288916076015792198381155103838331827244607808979455293575827987432488115451394788145415468409599451550973868272687240376054296545359145865791772260004838389398969108717237497492659226135333577942168583300099830692749706995351769276117800991875265182297975682027924359562422112376993284338065786474099150958340047570057434553202863883127579559581826044437491875055781290763605599015081237897721177136330154753044198901903794963706948585167353155623043102732405215440393748467565448678425110527728849499205190569820297193828010461211083817941862953083151889995839525452089373657665350969857532873956651575503597051294019740052635616892882350464277595839191983733734891877195892605373836979020195954218684711424859362559702267761575867074816084578280407168835999698425299619219285604831110707020164225708814817938035800614630338257681245021857881532179132296101350968848441731321877968178060157309353991228425571691515965338858790404234921123504939436843207960122237055724950647169198614236206608943843194404469375636778376293943248985770822931916125059933563281508858197820442247154568038497224760803857764783752524819184881063872430187829783431737402372204581903046599157854231290689326803021543544618039211539649418037973769253941743423921868483585050892577300856701422821219859885238345352679509113281396537250788554735265374443100364029503042145156023427695288915391528987267961438791408218835137569254499931872574963716084785606375990327310313332724)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [232516304018739833683519169626930740250209083999941718009787631351645493697554,208709403989753979929430320979849419795,422944693235285394144416646660719942399856486054857363618385533988,422944693014606036259728651057117645922134658986518862726087744644,696981374102783355927101626065837685742741,19797929666752836502499743209004205,15603905024176264950071302572207144998638523576318790698954808177720311107371582397628,3464762925175652649039697243269831440952440159579941867148648387616037,166172486007351006521848634406755114301,3464762925175726319574599173379018922850717068650328633900664487845274,218840368692951995351571868,2228558066273847025726294826458,257527913490109977001729500,10385851615277841612275916682862045,2545509405499051036976123715039,297428516934256593191149025,696981374102476294812810684511461915270626,3464762925175652649039697109459913737569194787088768791654246608969194,169104836454852893399351201020595692240789968909572021428556574554073511981667488872668660,70273740860558948991406365847072112616079973334671934717235267144541288183724099747902352171077639679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9459306986601544331264473916041484986190052262557736056024871634607520621595744014143471090014100364293318342850581617635278617651746621859047773981440819076692455592265332039349497073251264466423196138336748387630011178368884884295574843888229206264215422794506857161497796238331447331831296664841924084849333437077444548221474682918939804369554262574575576542364066005977859370573804628254717023692298368935361674367890507018520302541891469002097884908238106746862935966495678668566345019882485846585132325468840138046143845491377132979672847805015531683837044855470082234304929175700576586792773058837208281279661818614476491108842066041225097241704514667915078915457867638817605681998177586579143590379227280641537458482278857697921758361567923933539897307205965911837986668968982745294148804313513335580610983300803319425853185088964248765630290024647582521629304723668788840177216508820493691759127828386101221806743615397714911374093900550052430072715755249767121114179808491866062466777603323658302271386990266067016636071269505782382539710701767922438268905416267476021997627477593511310534294595740171561134206261915220449563126453437368808421359933885747400937001673773713146470027987988412226060636286789064864883707669813820367559547252945455567661024407636563873031344924430121837322433638930255153407298263624247024423448589414951393759774967347794164325758860305526892374822692936002033429821492946920773641750248087227639946808811841310459782773937111437143144952138904205890552948672075080625573687796604295425281258225697745395821387655888904166205425095528181859043132963383698606413179757895367873535284604085258774915049608502285012208558494394100189103440769795283685029786691218608815911569901622848744900411296866679231433763945226075522541927468182022164765331033621827666844083766889170745496998465513696002028530790631540512698871704006685447184244412682484007834501163136077155527585162419053092275679000979078780901281253875986533894800429894079892379274349061102129474309287875619850256366293018333426596509935546446643360770068593014905530592161308131592163495939392946729920298198022621107566408183955531364788424704258345935412662778706695476992256323147509145209062631355392859971035875197198666868452837804806741905480197209528072473383142094874453442321819380354077941451568663994208814018204571650575178817441994654213236339246342699294256675768251262842547584571339846798927920047546882877810812276101216953021619770715278313789339662110117291453056523857535371121502685301552417701169851299838691504479636217947487338046591790229116820981146126599911156323766666610718772049992718088960352520094046638994037491727355085930316716359112008097222799931406978243157728592964025506997923553148841368712315688852350770585602263249297242062928539341793396429356248706554362235238035733449688524)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10385831759877228674468166723477046,1399406601462274136352246328366729336626797,1399408595466636017189763112753552100630126,51628990846509525910611407599745756863332684695845078091865769,27585226001110549700297291700281003,34388838702500582399660,285332469561559861776785069,304684285551311819914485424,3763492480676610673863373528753,2416730997464582686614689029811,3763492480381300674281539542710,3109856503120181183861853429431,4090308651047897095818109198008,305890702469599640033042105,3109858921414632362678089490106,2337514919485481402737951383227,4040787420632753455921579237053,4090308651047897095822404165313,422944692892006401028984178429535371891203999275784660164027522755,295011108088942715088805573,28383337883031514363438643582962771961140226466672610422603179875518815944,37045314008291889782474,232516304018736539460454890885718071236452437734620756569852566985258832928459,297428516934256610371116748,28383337850123833673120768532985073932560781440999530257326715195565711053,36455018197933184130767,256315592694814884812988112,27451889966313866501842,34831632655242214121172,35126023839124121132760,297428959638095568348847835,25962752021863400093072131648691932,2218613433034261641730739707613,914746799889189085788320324952080806715104,23041728512206245164304390127394533,25962752060549764262578405214035687,3109856503562993133419739553512,3783299521305176813237878628073,275661210506397087335587563,290168320341799025710210797,25962752021863400093072132722433774,272040040677724198036315887,422944692990086117105902702695372499872122699671552699825663155953,290166990302589735440490226,35420883505112438841078,422944692990086117105902702695372499872122699672399391948771598071,290167582453918325531746040,25385314167316786224890,3464762920354127438331764510403747193439756350374250077880954649485051,14929656121781454110424799922888446,232516303910900047216176250698381396359462950936278948635983136487091615997695,3763492480381156550297638575872,67797605706495997293460516603259199234,37192905966481298562820,2416720116099134423836301369093,2297859734160186512993977933574,461828554846816746537983752,30992789678531565876414268742541065,290175255524937218701303562,28383337883031514363438643582962777408980923723004489562020331139485310731,2357324384901914691888170344204,123626479682905264308842688850356739854,696981373615817302942164531988236096937744,35421856282648058961683,3109856503120091105275994414868,2297896001934774965064701189909,2287990063768852693607158783766,291386101481408735602810648,34481304692310739782954165007097626,29856964820279730287453196325003036,301058541308287839143501598,307090477604956506113711905,422945697620587958872479951118890786772446931659930627102850588450,207960034568794951560470307,3892234614885201898028365324069,4143813095423581990,301057360770741099560050471,388084079850297963568537384,85080734004727866412416634278225387306,2069153403604909319688953662889611450523435,270824768565526694137339692,270822702530190434909462317,3464762926983458011689516018639498250593916186053596560853401007464243,51628990708808668072298255762511790248008248025947751689658164,422944692818434643542134726469805978525853780345662033164738928437,51628990855490454453275264533216518044900003025698575021416247,261155133526676654541414201,222466703393909317098970939,422944692891970475126218498118332109912425669609719686411750121276,74445774203715787254945616538280206141,51628990846509525910611407599745806380934256111056074056834878,3783433726238289540885537300288,23909772878988867477313,493260478438632557954408259,34241282748907394604869,696982703330798934589699265315005591985990,252573927969500865359210516303141838665,374785156793719442013101899,3763492480676610709049088319308,3763492480381408725489834434381,2822654423304230979103673425742,295009779797257610433044304,85080895838114635599865756829499793234,33059303711606328696660,25962752096817538851015077942566742,301058836456188616423284567,295010812923025336249753432,577178715886279451109385750502753301634906,270830820106540948193812316,83086161844304760256977487909752545121,1842265156787323367406785077104,3763491271455481086042254516083,3109856504005751019983640272756,301056326780088714058276741,760352446500229135947743303250734218124742609576304608,222469064865425104508821479,218841549482691489252515816,6106033995450117259043009552886541521148476380830866776045,222469064847410705999339503,123633133254211810099466530571165114353,213251452288449572252802528831873869501757560617569784918532149421230370290596407878500008357290476589655270980098568198898491391]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11124635737484619547780413955909881292144570367730214990400904354693148931766268828932644149824012060224494390347096864648116762314384450101200202949616185874141121943826067622924219075210797974034218684259947821151015270071281574146378166419430254992450693326287674306647198020466000967389868378097608299836116283842056670188865237134986265296341191242529628256665564073760301238670051364982950576707613368227997899563857382078267996364485011592557349003945958234576161342580527761899291166070902234681873605776547251834503039700655930670868829463270274668625993216233124217724081533260125618528737355593087200809831979768759508492134262431128838764839397094998029887607760817208562649263863744881287252308803814439733197272806336506362151218178888838191668734210546762795727801325917675293056752453217006840508438010521632519616961258326082633895177391689243424019147426085889239246535501772617391818723513697546246512227372828123035249178591405226396674074951459105286706060260599340547555484415126482134034742637395853759385983382373411175049795160864473663420029534466830427820456916883787097574869586400801468510008829964707666967986765777356865337507833443575276191090952979041020076959738101098503882449506003424913467103804403829571138680655328956576811370967424419750561427057228798844892831667580083830854204469569337224265961191665607837366520321600097877250809135148431879046592176192881614889850811035057874567688130135223798889898663174453575583481836421429191530949603112673743580678964135181501837824076933497999513411922018340274831614009831766060408453641349658575930738859155512328125513239742156315218264979824028817781293794024340828045335791504063118382219250691478323415082386854654744703678453811020931928666787094077178634571193714349393527761359703916466652716721051499907767849663420035249896270882571947296718473208652129650697878109297450317547428458060235055647766670563603029879822123265294033299015360895446692532420283151810183994611626100757013202217007980647098852296158730031646455061507537560359915663878124231872923729526900585713995504834182134846833194051148703300849436881056072437691708748017609887387143195592605802619119680069490416460149981382291061274021704664186711604352837029865006939487683172502069175166971789287201569262489840121366642419265279667256647703491199898024768504207245121894556707415025534687438064338496160779675690479082937112494268973580512755521936253946192250958785086458128174119357719187574725834605977500780021645177195303131324341756277611464564142735302957970148861337685294117484740499526778230440110434228393677085356994333192728616364875012163133814399546678826660975073342789955048801406442933273492823523358883312045819228598873441981233803503635476191745351159297259519293066631979997262572279799229592239494126629092476627630825772182479550069960555579795851417065871117168387901183291906840991183427002554661417158208553433526560570949099968111067630875214219917716636708483154685980783570046957193896094939657399826299738667297165496479815112749759025120271806647081840951340412387167622715041833493345499674012091687409390653906975710653593713595054569116969630053934231145510723846085666395809935791852827483049528505375317212302893376476322752314463331072668425068163418618232803368115552)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3119763660248158914107237441605,6302367029883870614294221728820053916619856739643834671289,229723357652873638582657215,32617194543530491060416,422945697620587958872167620902730193362284142843466169204257759425,25962752060549764298615998326022339,3070233959825051595825124319428,422944691886560608848267332984569042256920180592774161068121301190,3763492480381156539303864475847,2060145022143431281212756730056,295005647150023188899537098,2416735833167915194939288625356,28383337896205996949264681308391173103653400543199789952816575085003317454,28383337896205996949264681308391162213952071519615525908196884270218649807,270830670784978366701150416,232516303749100867469886540030383926022101508564909615109235840500195428049106,262368634679266714182951123,19554233678300153756698561294377172,301058097577487400984387798,116986019511631773278714811225905176792,297428369414349415783276762,23041778062448813709110373809430747,2436557382677474330519436206302,28558890586300848794977315641630943,28383337876454719124210257352450103118270556392759907117714031512541634785,23041728536384761556596974963695843,302264220284781517201023206,3464771155711938621336295380112549575038770714685294831439402379419885,25962742176372263129407868882034927,37487819466748268159219,37488107906035924115702,25680714304861597835512,4090308651047897043032960770297,51628990831538268513202970831396809872166807842654754664521979,422944692401553943117014541308602174345102313165977635213909336319,20852822964247396924877779189244162,3464762924773918137974949540574417232308806761600620713528123624169734,5709671412662073875523514545575574218505494793,26714002272539253154059,85080490189924980418096507144166088972,13827159004460654736820486876101890863656542478,213351479155266679680882796648219746581,422944693088177802516703018710693911731193318292618301775794839830,3070166259093691409269766529303,374785747035484401603125528,295005647204103770776641817,270826097397764715659141405,74445774203715786664649797383481401631,36749301299813494137121,257528356446190115056558370,272040779520321841877623076,3367337155682124784364033810726,3464771154908175336113690876477170242010730232788686870613942942474536,3070196483124643542324197761323,3464771155511071374783752986238714171607869639716785447061511201530158,4728307938215592944715457995365783331179536698,307088411101201899805122875,478752777568851908727480637,34388009943404070904126,149555675508627120747522684244203807043,206050948117094091949500404585345524038,422944693088165829163691724301226602664162350588817175731407593801,3169263123504034417097611059531,33060384707474399076685,30831481242412103922122629107851598,1904773562742534361958395407197235229752511670891737652085758323584393589281431890,3464762920756131668611704564936738084467635065232640592263389423509846,13630789516704225927292148277977432,3763492480380742148762907877721,2060175245436675758910058471781,2268149173217337386396398395750,2268149173217337386396398690663,3109856503120181183866148921713,83086161844304760256959469112122810738,253908023169185270478725872963636601204,10142324010852117916111627854061945,411053226980487224038826364,23123185018779166221138430469644676,37192869922289237238150,33797822254624552362376,276871759909884328860098953,25962752021863400093087526422356363,422945697620635855204539853099518544462169197890179253021044547980,227305210955804590183981453,15416473566350498960768513977295248,227305210955813386277003665,37192960029470452228499,30698553024673011179925,270824178341844303851299222,680645826161727554313344410589044968661400,26861720371111921394073,51628990831544115634822224135362431831268703212475227822793115,29518339688731844583836,51652612997558112592285,51628990831541923025619642806952492066583347431574073129214367,31436639006588096061858,36750039923142027223462,35569556421802632585639,422944691886560608848267332984568312040656847561223687971110035880,442483380261466868974723497,459410703171512495842435498,379621155166037737070305707,295004614078322860752019884,51628990873447924089894610188076164843731300057669311208006061,272040041236183747312165294,218841401908738899576103343,459410555597559907776635312,301055737187024657055359409,499298908349725261288808882,411053227052551430178742709,3109852876490368361153159930294,3367328694677325181649181909431,4209143639198070324804252410296,2971186667866548685143282327993,1109328479248702872074074792378,3367348035571725408464978878907,3464762924773918239752462508703300754422608421712068527665167538758076,2812711000024906160493820420541,1267792054142494204109090365888,29856964834787577992600495460950465,10304553583165017636569135665095106,8600633083084024112648552952439235,15091123008167146522075523541246405,9087618921352024811390322480587206,85080896363065285472934564519535354311,84416120145510086074261989878813663688,85080896432395979681468193672747459017,85080734143368688331677951454622818762,170826001006506327374966314484598219211,85080734083947566003203784101304639948,252582202588486279082914496237014229453,85080734083962073113039159651401114062,70456386216586847059251190246918005199,232516304045706362971893242559804156087274021881111640288543912331063122108880,85080733846238899944036504130804294105,680641838234351290371258127511000225194460,15612209517943605191394862202922440310777487837,15612209523925131172426983630989572082039038430,127827189928402854473274533175444347934506573544178985651801313989260979796048155239162338,14274186705065594804948363146619334659224281571,4961077789709088819756410569849516814822457746616255908024007530783204,211586961295173613380837861,3464762926380929765967336635689394074752117015998849064509378038505958,27452034081501942358504,1904773562521570637428723436961080236447114590833425586542654700517253639746527724,15603942082167065805218454563403497269174195585208000724124618574425727769995136377326,1034579369467819038841053241083052052128239,2228535088418015971499210842609,3464762926380929813860745558642915451705189751306924385023766509298162,232516304018739832879535211036041704273577194646546977231007521679240235753972,28383337892912577255853523899270042186559216671200773045093680104283742710,3464762923970351036130838985916492611053980257971650016635078658925048,3464762923367455030389871381927466646603047461226439895545098246463996,27452034081501942358526,85075865770822369042751486915555172863]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 37279770487982849882917149796931567330427067372498786206440870171730010004575735570110859715874680032564758123680254585792491044853610242130438542151612223037050999890271966064979286714583546279683831430378896937542832278516400958935187571038379990373990694314712869415197154578913247048194123649182529660577476801679620886773445487905447787123296385808549160834198787184839082285526185395622085194613954469186360481824812231151479266102318801072730329350701685992833011698248265610531784425746094222830998202122892317200108864205013526801446259048636419038636486966773873454015473840548255344616936720648224330392159144006402390120154386440527022326193997886402434949571817091689593080228428485904855132026920256640031308116801193530933192018302326104116523114360151523309889505544406560816554497431482014940514233041095962343241301810363103148911006745276050215084352946230441138194023135361500183510136221598437136524971917190899524938806262764125368354456352338329938885085370653258650538129878177748906052087366878422031811630145966034412072791335393324589316588007200051943946732955968835182525649474393069509231216553082666406357189478783485719096970434435486799131208253828390438803002486987381927594593794402832532579614850904252204270034669112903869735997989049104046661982528078893753793057242590664100790652090973364665994289205940623693331696808963924902188587402901869791956616481465815243922577728234446086239891642803308798927775041875536555389568856968859624174930178364163951506991535265196819445549290714800934894093059744321319939382368233178349064260469351984890100918059376979857590452497524413619307957567856014639761784557299936861605796922908065951940545676478378296772687458654611589457776671603731198235504340291538931325378824931231978971815691780182831937828026944311609847219398735768597868313389656416520572767915213971406666420045945520516899088322558352417775508749223523313064590096751174027289954366291011646220046834225814399717446165905635739650914465650280085164094484230251172563042387338967322661578646613405092422565756487535291341472644744139195595596346888767370601218377481895553454291951234808196307070976767805830067190264891052902041008868043360418056565453087047561903434872705363057773101852757145632220790472101934457239455447113490064809212898754492566769000603019666168958772349931100276396734595979442488653163742574640957749975174372751535461814804255077699988823749502081677017651921413642552671532778239743291818039678461756521786996182033513470540866773412539698138635111105570608645799098118109146504050057566452817947546510935855925385189401450690634414797567857837584862332439412958678537328800481257064969978576108201421470183455213107282064065188421226530311980413595259985715748571559154613033494001661624199959622747841121283569386215114439983089698386949118582782819599019083348261763902189800887509224491001126770291043979975414420686080140580597579709373260770110618267561050499923542712661593403869551424116564095344975851568143109468278746443698462707602032472246176310323639978572255824455025344633537334460787584839474466416121101051957928195298545442787162711699692890881979867290515973075726930420250688580436944937720605999436397058962350387559014834156551469500183763659316074334122584359350870790995546176630804980464746906611526602977133696467447682697587332336092956969427977801849238912945084800959469492771482847160529335934172136052931942981598673)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [374791651651070986844611073,691534862065506381993547226121776928301636,127827189958051962029231871649042909232808976161553057735126535949891253126191533876224594,28383337861639955118262965034948172580582861101115611970042627426332975730,279289906552890390252823168,2228560484568226127152182829698,1743228743095197694121862144660,1842262738935684133750389154464,37488107697127641096866,3109858921414614328486222701219,27451853933118800962213,10304078168249422613473980783993512,27451853801176330838710,2080014525801965732132583763304575209906887,1904773560091562740351666174970219129533863545823299107784218956274705408346464970,3109858921414632362678088966859,6106135769674617500949212298592115653914454674473142854565,284121477454383237738668967,461847149182795861154800553,5567623953060156045070591445702593850666040820511005490334006751699897,32321794436768246932410,696982703574088819461061451322748981093307,422944692867474494638461211280935681029003135177258851536900891583,28383337861639955118262965034948178035734799230939679444444058980654523374,232516303762554512328810209566295519070237183358578841946630802676467916252148,575682484862627195362803397632733857245663520704636666490607526187724339458527796711698164512537906684927]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 57618617819104563885564835205241805646677464377344257473021921782133535408109712519865237610551779892378349057447275684784848978201739997975635406900590995703913247166375332437687072846268549541079838236836175273543925823337257299331875024386975874691473592060748182922992631170028916069438573585671450816186354830849503972914628505356186565030207660035307177430181860645559700251091007374314557686940787839520622094050858555263952657825189696396762548926931150350769813291719949983593140687299912674051954457364267601269965438332598919531891120511451435183184982738067792150466095634187003645655432238629721934379298877464446739861711971296927119044850712446728642994515260603849211546145252327995654758633700947239691616990833173521105064624433458154503844317073206548471885911466071871090200921194961100115775974689285474263739095172889281490235403959665576058772380627106852926736658679240947844103478201020614084458148584191600903778179397008767852441377621122650567914582660768645977050583723405386300841158813849411899458135364410449333504431473470362741316217900538559641129340723902185258451830517194100361504846837784200083111711412951326053544937093813025056054440868350777354274607628802480629372108264850691581884873507824610747366462687104120042275227108411855554865053252735833845496332324384927997803913549642630268104871960130026778456804847332770212154082267818716246398919436287324348820342459638516756283427109413280285277647541217500644984859196243221333446747051656415159270839396906116215685750361952289413384187793929853817850500547399134330172451826063913880016672103923474533829555448163512624786500053973596799360820199930957829213279109406054777974050237750361523065877642785155851297851762853170199825678327785374347397665629542782016778508672694775203336376354804417276148749619564040687747037292875424332189999541420800148735116992148147161562051794534679784942209445209303183923256286709491388113438379294363484596274303986146700278168745078956915724915897074157418083568812710307549095619859373649786226394514751332498356911339830941266791220994867007278648313226618915901438728415832271523532578245645792450845397927154845173780960149785122959177577996255876637255366412871056401273724100619073780196224084025841475539606530835010181946038445379762389369706461553946554441179834116236560533220790951730503299763094392850394681381055807407635833361197599445970933437923569765747176677388980147548749262904381618751566855690670272985898339976037936448402959072442812053981364604571903260955969088723849414607119644425531891468832772720437550528757405947351519932901455517290225158111016507745046228894912285226985183821524369188315748055442073036900388044554257782839176130448876471063970620305872284901061499077215723644544220905084832124567821651459602639643289091137708411611504163935400417114442541119855690588896059373347818590576285573178989055199120469357216840551651902562)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28383337843539404889643997645120122710329655565538266900557275840186852447,3773395998924552176819246736495,297428959638095568348947568,295005056854228226041062526,3464762918345258705618402166387014530983282609303690765902910019511423,2139382856949714265776266060929,696982698705854903083654755735878830335225,3070244840157428127491186435395,28383337861639955020171277432519854110878074402473225866962242859365737806,307100807313395377035978063,150907894869622587603185731867889738111368883316050,2228535090779487476296339367251,927965128758554053046877837863546392833130854178596182,422944692695736214819122514612602673464327503759983471441329530274,3109858921414632362679431144867,307094610036051128199587237,290169647480448267691402662,307094609207254655270036903,422945697620635855204852270427965069632560499295675041425002505640,212796772756690750714389930,10385851542738602978499239236576709,374784418923954293264590279,430393531643407235837732297,305894244640800547561448907,19797890041790804217986280237180366,290169648056909019190175184,290167877313593128732337617,34536502762275232359890,307102578525087812459996629,35420883443539787687385,1822460533715320677875035842010,3070233967941727076852239115739,374785747035486605189785053,295010370147117765495498206,461828554846755158048351712,51629113479081157821603984466096119345895195307545268688168419,232516304018736539661395748108228363896047370670620803442099331703472500155878,1257898208186355214924024423911,1822466577016127052733388957160,28383337848475918561607615771585030258001544821227779466536748469195810283,2525695107773648283055474550252,2525695110135119790055116449261,422944692401497070972871853805806445646710846219153404074417628655,680641838234351290371258073467804696749552,3783299521305050719057461847538,1842265156787323341012868408819,3783298310312817347042902779381,285340734711847580704876022,10142324031407546594694035724641785,1638884959825383042577128812722137544336895]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 562481201243294858241524519593127960847787694267654903850366258655353784381128328771432957526985566308394463069486712298495953318842332116731515129303239382247789859519901243571255974684464731136573572720133792105277894326254424567623781671767897259498786704038865207052680344020240119667617145642858606654094618030181678191853251679154475461300833800120718806815827593248790758172310832489097225596378474494198276168242186710605694515109773000183373193659275749728033427375048420692553301407661653235649075785767164890408587313403437203508228377589926190933196222455791611416059088619124854727775176789694129557118339907277679971642646751662447428301439882453860571410865435716361067174398744819053781446333348165680433875419751381418900826945281627518834047524227517680072316655103626299246772211475430501770666255027534919915924194159335960925565137450520737177263479582897459900297252183665783931776430356935577379674051225962586801231202659316000142225515549192361286227159772665072564081367240609673703407951312003455867088622290892223013197471493158059130699005466200479816483306626430404822461467426899742813720891379866004705694255625434866673896762077067448987156798063997265700924709161951672770761366588501298926392256681768075284987079277732263544811368937110069155867011044940439988064741773626559865987098752208609138879261564741281200667162777613804557106610088718162266361555782182871452960471330094506806461625384259347281673439223036679717902359241112053341163608639849116531513563404643459847109185001801315905271606881156269697149416293061675431037410151032024889555902410918948517612744586201569174518730794800924139943892656964531152882763660133619576909284592510727957539057046674383695502865913173587989891007262844176097593865992395938163826545830922457308614367860298151228396942671590942111952407848146154354120239095310437850290068606160303982017776120085827950248253799099475371445152074665299329895191132315378231199789809247835323824818200061925995338034194558928730661772804191426674169613865267200151913729090950225895939668628207994828711629696964034089086674213404588737093451498436725527685590301073482515227456053017041191949146240615057963200980297520676070174752444953219918180204390018799766149769676998899273863531865917007334523561994871574903875772195244583124223711810518711549042505740236717495492876895015137114367346624258895658796313523667325584043165148600041874007771270653883596456255023032187948790697247675742392208394382823256783350879316431796955863931316233375395373498185139201170889940318058821490972506140185436974117388514915475592666225267819281877284756912669587887375271835625154610449763981449469963043932190534344265647977148037232990542267026410801752412318423370352202329310751042816483818889739445555752819826862235799822849355534027219301407861527584875561594279321688616924246726792182253240394008085351115188242537949511730936012476045703151138092215724018495738937060774681748828977243169559241202493939911654891420637495284151873195171047883133683780)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [24421288964529243791253746905589249,232516303964806771290562995617790165601051202925038283434434188487374106699268,3763488852275622205095306241541,2198841456863986158979214943750,23041778062448813961316353404708359,3763488851832612035582506214921,3763492480381246611295070234122,3763488851832612105955277448715,379621450331966117467989516,2387025266911683102404143883789,276871169560024181851694606,305885389230764286928856592,3464762924773967288589236276907835750970916843814787200083126958073361,25962752096817538851017276697388562,270826097595949486737204756,220050179631829449866520086,32322569069099636368919,33059411971728812844572,22433835080338885355038,290169058301530614695241248,290166990302589733560690209,28383337869867477806783294319599542510320295147885888551793922378669401634,307094610216265482038650404,37486918810581583504935,290167877601823504884573736,23319422911065019688490,20203696714369596246749858442815021,291385954105731089848116784,3773394791769709966293831427638,1372180684819442497272825114518492808095287,2832519253416520878227651765817,19960089892662723320120210279310908,84416120086088964778120943507185509951,85080734143406172115689785660422923842,85080896432393562271902303833058977349,51628990816564453220298483863502856821802834161453228658435811,423142632894712304760727271,3464762926782664366834417953401379880010693901285069792858244371097321,51628990852495471241709453226978548530900619587077729539762061,10385851605610567035968202602882960,232516303614274804855963628708824045275689640108528453009717455287297200007060,422944692769296000780685179809815403084208815827311370683384899490,14273789207412799088627459738562970562116593583,470409552810006553841428342586515916053776556377269303121261997762807090935079458123506736229498268321680164144457727]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 131632052676207966935176276201998532988354392218721829912136904645453143052807491767171491567624852087684644719254547532145744273069109320385151378157234118580529368096366606734906006712577315870794934890510062393317535386413735037162160958703177821535881343819410553409103962362449909318570226463006413209858061706183807564645204210750026377441051891733642510868876784256030895590791326779601161946954565786130657088480699387550891674077367083253651967171280685527044986237230429857084577996104727897902393549009237235199545132250624370428900200748260331245831472018799253834019477904242367669808138524302640232889411766369604916066577647444619521182273128579541529275983764458514110272026499788247433719143407227341192172779132440303197521672904792095550541697655432434454931616266622819227113062567854204971596765451607416588755019815909319261005583798075787789822541173560607847712408991137133017509745259291324747494952198406633193961054256877139681506153418839157755936799911349069513913393731456867717098991213917555950138822200892833625141788066461412408305173000132866722745957976228151943498681571064849199482540390593917960981689922876047725429439804933266149851142694744859871097075099003275944680510947102464793683880849375067901394748292457618249112530900459391457524057017550351001232190273925474906078739102171304928343994133880842751509156678456590945609010144464693003791418335374981264137825125887504863371860536810646367736901101758632783904700159788445121585268125222865198316397580286860079148145781134344059648586733779649535927763871920692169573634527064629720814542575877413416577720946647022617335168199823632884991351171960707315487597582613001861385237397994497493769191223905632657851069627570121897700130993113256376000053311946969712846064551708602398848208362918053315842266192726986358187190564518468146623610989479753931939404092323009297488326277271180066403918400888228948666432093159247430832636620521841788888514919977576143203412957966474507012739444101044412534011698581589955575751111153799434197788024931684791151575524784520219685168089888426330525870341967549233368735410873219355419798032669389499358631289881990199096057774044066865016187485694972555659028385772025145072978956876195073801034086543998928911555607371223271666813743509149046786302656022248706825487652865416653639094850928531869917691378598717279669688607579688738050895868715508192726263485239566163645944411993900771081345404477099741357808367094487427012734112416733786662310089975621269443573945900038623916650426644397562666770028767653737320475090334962616318057838260305643925991230252770692927653503413990510339917635909959994527508730320606932560802822456615801622800473235823375753086997760890975705422641578886379246864805137794506628107706798709142626432209617256319093661953031720869784010368186613228125355045977694645360248550433559695466324488679602535494477828501111344801036052091330803220648258926180364731240)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [5709682299035464655925693369731698959655413854,6302367043037652980993467268494001076880228711297838917727,10304424798714567805537474441619552,8296868201186762013850451717131326844017059938,275666523384999464892770404,2525699947904541684425098733673,422945697620587958872479831335509622086265642308987435906635835498,94229997675,30830500685095895032000235791362338,3763492480380958365525756193107,422944692793878787889388596426692705884151392390897015770686859606,276871169560024183193872772,93912587015090444897029109471564885235307167197629,162184639830051325739460424228714719678,8276074915343749957855447611550144,232516304045709653981007822113433706028299580405754495609271167045850220112323,212796772756637965832399300,422944691886560608848267332984568555479098155728569193917666208197,1792746345847420716211414247878,220051213172135061398170056,307093872184388361979374026,1383067061293505664172038543856636641683917,203120790380200595991833038,224881454268557395223292367,3464771154907880986211404096289087472184322414623036073875711955216850,1916655063575693999298098441904903649044948,3644650234838854613822638238166,232516303317705517686420003973273918845338365076435764516022374786832990874071,232516304018746415701748454451099270918508683847684091719640295265566534314458,10304583310648117730904779124877788,139579116047406914187329197901857014482057622170077,3109815400085126236027799644639,2525695107773648283055474649568,3464762924773918203834232894249697910919299051668517965846055379446242,6238952393273513648507447094770988768117682419190248478194666757236687567285685191731187138250565248975317479,232516303317705517686420003973273918981477234549463508251923384224068541819370,34683914569881133918699,3783299521305122741461758978541,3119762449255853519696972196334,4090308651047897078217332992495,1236219569012756009489118250324777711350150053177141750,1053714924652580042084010682390563095941817307922835965,295010370147117773816506879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3798406659288385507955142515962264561929152479921720466281008011860304654864913391885300950528323240216148893737075005650300860402728507923336272863136655154990375526391445145177272878834836939365712846294917894614837377485461719674567650364492839291120717100204347785384237235773217483181642715871248359256018019565968706981560303786655281950392786359008517522295765589668568193115110294775773646892484552036069415868947059995378571535666084869742292789144151546663752539599416669327573508539388030200387012937430762252229259673159744158667152867384623746621306444175931214642586229942314574548001187339966563838866555123574289050212381481337826104540640014537844771694423872305511312802129825444486289782081493547011891088267325471453859479999984934347963642832084843464277645378635600198913040310311777995905024133243256101970333371855444346633151790524926933105873363790485898142852382771460150101635196651206310464791904204025680584163162829812422413138667673479835613998686667333746240785756473332915485242450746356226968122179172955297070783683464691214745459148177457171187127709115155946825487848981792400847828520132192987742829794978214264857728496965023343405440449466748597583119165853643342542839415417277425545934054543207775157637252799330975098738920837807604350842852048519699033838154649919851345708495908204773752200043098641740950355079353654532165039411995538437423138155978158388536475844819014844077609834688911166671671220101320542656594376693217471394289099736203631176822535223696939856355352533107124316868806380111014397081731523938113244922395429707649720220361626732258095234061796473562609437276077628152900344575737977794973188013532531971154541691450178112543319231076261581019294291010044682781593340070382998711394292687024340516282312417703879192380536823831672461118441089734140005988406490388969614212562923464347797666101498658447654913101825641030782326831340928802394261113335681446230775397221913321908721897191300540202669617525511397739658315743158677846758998340813160377673640557347728326734069692391159657886354864839154559854507798921037702191770661340908025074356920414258166607235454472076080192303014943165404881556676907942518205716801426987317127257213926206141765685344648720214253265979715391266472707104996297998597796518409692010577446240495880084957810905027216583971578958371189729427971667695768595880329897687825537681251803103161850745982390841360305682385588291030608637684716178517725211231432259052194487664470297804196795239112439361770969040857848066695190141696317857368400429733192908243893637969537198296393092831902643308215864410555069128892433392391503213855651520716847261422568496865033434451675140190990123945749841662540617530187457497702494217310213521816580295217811984672160459284827215363225007621685635105502535424892787594519976132255500679314508836030297205471717291981817671862585166780900065468542684377401094883300878991866009672886907157115772050039783141525807446546296672698957410991621276)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [270822702007711306288638465,232516303587314858188763946054557308184679998469858219834385802191819086375428,232516304045696487734764311167211761681132116106532990542434084821507297421830,3109849250008075445639591143943,128627310138254399668458335252754284172585120606728,2080014525801965701904715870424972638726667,1109328481019049873395005073935,28042221911050895469073,696982703330798934589404045295049543494162,11330085368775503885155772556734366738201618963,232516303317705517686420003973273740553732922036666267663837837020453937490453,646734920017942783234975186999469516461290733538281486087752919574,640152901788657959066355310269240114441359790075747166634358483479,651671433689906401361440094547141568382343726805868381342375258648,659898956476512431572214940459928320907257406134036280659118303769,646734920017942783234975186999469516867395519208967641752329431578,673062992935082079909454693920387124541014507388418763901330663963,653316938247227607403595063729698918481221677000815805541147355676,671417488377760873867299724737829774511484170754948772924364859933,78947133791252781156613182006771181258227434812772005893286430,232516303317705517686420003973273918981472582089110015269666719866135171443231,28383337807337099326955566891268821619234430059031037177457997819577018912,3464762915934704507685005724031838576566544400304522373450999935183393,824300440224412052424041050538487478253944760852406544024096932643201558286229468733027788272913921223202,232516303317705517686420003973273919046814772717330083186962528733664930638371,651671433689906401361440094547141568550689064743498646421463018020,232516303317705517686420003973274052851285963901068927564535508209219343165989,268409573870058940658461237,295009779797226828402895442,19797493857452180357076884233923160,56377825827973983316579,28383337876449496036062131811290052427208488420056366732531623943951886949,1802649865275917742887087385191,218841106670827722264291945,3367337155829698736953710193263,227304768017763045266860665,2476177510334664025948669979258,1916702915783829464412121803398435084118653,18093989320935847619412965905246846,461842574390338143584496255,1383065732876925170937444827495326632323712,25962752079892577376419072032877185,25962752096824622490822376517249667,1904773562190313784251792591501489306921126437959711992490343687068620040061233796,32765309057824266594950,2416686261453242209030447606427,229719372543494804548070050,33059159596418252843739,290169057761098659410782958,3464762924171144731877251207694045312164763125894878071697207079119658,28383337892912576446627032094978707661323334973196371933763321676526693164,2466273990020326920764349262637,28383337874803991478740925769447310017631049128425809421838116770601151281,1822460534305670535827316452146,33426678830961353567027666415823668,2466271563903627561578576096053,2466271563903627561579650001718,3464762926381027821735247724898594993433530938530827478208485029489537,31732093114755835898772,5709682289066254677631677231211268719076354966,1822439979614915722181572045720,23041778044314926180703755565411225,3549170796562000794,950852806093569372071737764765,25962752021863400147132920974191519,4090442841961538353041260882848,6302379023333912089984649970136114742561229110391709019041,28383391821029617056666517465485380681762908204135965750222647557534690210,232516303749074538794367634136588137870111612001154454988447612278274259856299,232516304045706362368899094245766375213958944481326222073819148271145291000753,3070215825937757376390993783731,26861594019615182007221,513810151120622790387411894,365111831775401148487543736,117293357210999854917371566770408546053755241868218,274490611761449387114373338842778414014,424344179097800378008349632,3464762922563471071798251639706441101019840235443984579342765784574913,26861305789239030295492,28383337879747937901227248760990108672033187243945599997356880538125642693,1904773561638066225199730589407905580527609291821072422267551067582153173838506953,25962752079892577376412467714370506,3464762915934704507685006571694301629681108868564158297063045179648971,3464762925576479904783858406347620024159252704408593895564742304213967,51628990708808668072298267061193272094097485480354677372398544,3763492480381300654490329721809,2416677798529620899475105622995,232516303964788668329878264417930866247338146378792214094599175624671261273055,19428593695814069352795506221373718556344071031475112504569842124262488387243073252325,162180582872692704464125499089056639976,28383337807337099375998426490990738477018933727364787442581551976798923756,5709671416650001301315939864410575332089277421,31436566948994058136560,696981374102753636903678039636835883297778,7847227311589988588559866300362485195891549600132297796598,301057360662522765765618679,2297839180797813474023931685880,232516303317705518088179109813100003375740263291921697155593491493410889968637,229721734285345357396651007]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 167331064640824101637799358165294440402896235778267321758156691731222649615685776303906849713653958868017051712919572172829418026691545074514535189591897720586278143049742318651764214497699494950852261169309441820831841243862472916328513264264505188748493659088797094017292256211016155999759667236347165861094248815079847372125832588488280577018063926641744597874189554693894210019808699285268120291214970808931456937719312687827891144038530619584697568482396541878463077697787130131424460930928286310635191192759746996256593399280752313844576675054005265423648062702845169425329565303968102374608943377086361374758253115255042068826553588695288607595575835827373503294896241833387373877926299522472265812192855481292044578727978223174886248160826543247755768998599465837911680872134365992854106831979731404277867958965924130136088964559757622488436436523241475617057804480778546848049730215105832211054502215024929102352509156926400708318243222826869477502794129749461156865729168878611178989790065686154738922845276951849363380292235052505217165136208683803580409315785792796987523735285450137824787873439461249573915038649625834720541509277070180917536613773634841732411976958619402303828102015245098738132684486691826444098979659342065912483197372425751703610186910315634198743935210242312421523498993963062234466091669729871800340183374480745500524647164033115749175953661392277184912099140217811136765983994552714508445325150712401889037860811335044921769727971727833602605963313940123965016541285421805023019363326839900597654973129597387966912237502992538900399026139924529536799496479298004722361234609047378647172229321971409303588036466466249970952871175010059445862350487091906456149223778182480260029360772985887277266747341795027166659205984958130807295402056096071940742628480925818370121005946997597910492403367770652650456879840314896154836583785949257201305550652185333636570275041609861528390250295601680863384012285869349606648948827536321617268427854381953029196212369789700341522395181853139296349105599826353984149182871244923730994704088914167786079388782422449856175211092455736664092274625257462502960660435359747323334632312710336450541027304212626649011253660924360698837713892226607256202639954973014428974839524084831707581913394540461872716119794806513175600073765557079033108960245056077690985099410520312622545038361467203885014756245002482636408774022907445500322990282484713907684609323440650627508937008669063823903801532697927321934347832505773954560709245802122500611016858880023022633230657031784735771523453977496679814232550400765508699952986046355745494672887925611179343332760401156663669971976336198659676467556703557703752158490197318206389443097811462050072938543826012433066519024315527380615608525497895095929410019091981868779252940468690995469893162463278111062007926997926850304121937906426645433878327497244742789551844642998818880201862501448509915066328057326108811325209121579680185830078126529221642567377049640834953157948804730753867749866756452402192205693222844938993935832064839617853091129078862298964111008014417864791185215708840651646817715636995439815332507902334705987672454934829417442278157873975591253460615125696051677980194126072781041797107347309267882126732417105615049407111151241966567814866152017244140166743778)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [9024387426292149115675112204876121785485342576423749037057,1904773562742534371834436299413847137201395329735715560180303212359309069529295875,28383337807337099326955573104613528999877334367853067749987541954648255498,28383337879747937386290786636385653192986817722378640246597233216070626319,374784271350003903954627600,310731571484837950063586321,696981374102545643634264981916586035653650,20852842771282268052897047068257300,1904778990827583244092864407392217148176378699161722242584719317453163179944094744,28383337886331362593619658007768632359495895523793699214026663484508253212,696981374102753636903678039636835883822109,85080733578840224238141605506566138912,696981374102595161235836397127579852614689,422944692965455430742448183759218307294730283059172444034418256931,3179184781838457049551477845040,232516966653802157687533784762990093750971868125275240201984837041631773240466,1904773562742372574300395802150693323142487907315612297479015224855686607484660883,1904773556778643604178363267597894693713808952251789731347752568282447907887426725,188998433740744909976602600019365010914701043490613695869896275597132770820653788812815532,183777977266366529196010669,127827189972876964309776164219556909629355810277365778746808698230881498628064571846208716,46773672863008129773232949350451117808849588759871,232516966653802157687533784762990093745521368322881252550333463376651724172658,127827189928391995651611918214250582978226404849936887049578658131240969206560958796705146,1303830852043999468210096356116639453806081852194845428934218871774676508091284576672806776212,28383337896204389937609752715547642334658893641894102073614464146222263701,2816296126555575579056182503982830820199667671240138444386709399883652178157415835,23071097868742170271084060476028846735924384261056598462509412137562537631589344390563,232516966653802157687533784762990093745521368322881252550333463378850747428277,853413020510603961182508676457249666238922261077132502832685581160560236569648743031818618089662256688639]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 339936620154827024088753222961761831568930845779169586101013578384935433255276631995150241363394165912031612605121801421064523001176366584736016153263806719435130836418413990630346327267009297145598256325523680334437181448419414200264029031559798100417617345320257839817762960393695669943752778394896255356748844382297832161917256770875833715550906504043362328451857619365978485628101739717628656209303685385069640485081563401959246734051610107489960747828225760144042241809775981502043348731375424298891016828773904985937530848428314704367887096536755727151031301056061147395040818972263817750965703711727498005619017247240319672970763631405921859603066744998489501935910275015858104804243565182834984157183919415337654003012637002065262942668916021628835635476659522027653212429548485618805511474204950690484328626087170719381793333168779119133648096837763343783001436292507755534451862066343717363374844570066168423688021557861370560486722270887363654709174373800829356019272992360060137525605173246659857502066425055867233966160296263220523491291323180945100814622923476355942918499335355892050530262003089632461783655046414308292118366157215020386263536517165289801303531008649267912274477529330114262233292892530642060818360877904706755016569934190306175271927725678858113162355031485678165349630437997312063971246507611175651419391848834556297214180363990315940683525922091956970871685473772704208316225166166332764868619202496981535919836236137403618346003026095129298671112554643964465840248613254405042949508251072156435411990622393754256557135590576229425336431948661082447122327914051676033141279321747555577807549892262676649573615709484161839968502573833092888964502805377482287161456397450961205079733156163321138739156242411630173774026241058309857447301916358856982375443810992732941299457169785645130459996105773336375033381661215169665619612306556678473810170177758053257184488777721611870889802165709198703008194432151460913301492808624845977378269277479186057788609286731988843022035868466699175995596049850839075751430453209229776578144307971739916453189228300811761677941064875614232006493357989336787209352530750690467786175701315020347844330665219526297808523227408089265342488258523655396656288927949755235308416181879956750196377996452120593135593306760885270632381300883469589787584313118047775264031184390094460946872322772035114418659846235822038573279410237356719286156667131616453237843378881571179712026347519613371901708159752494272006027923102468168179747216861394143650891785834498157420729194716489534083805587937274824458434673494400744738615227187828889780330869214226030124798798364456860905104243402173047636162092968462335698059594265217846504273798008833382438748115630227478081346195091615797803477430391294398701854564020882858322403314789091809734810077930784457560307850856123982290838)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [310731571484983089895058956,28383337859994450462850071390231047786699245759052636370317136327466724879,310731571484824755923856913,761590868319520709046319225435911714858131985736439797766047566730506551264222022175058365740538512223765,422944692695736214819122514612602673464327503759983471442403438159,696981372966730681650517068007222308417104,224886916450593554474217048,1822452069758609631605758144089,422945898487891386480503178541748809485430765579068599150790487716,270820635972375050818727589,33059303885337755954855,3763492480381408787072150285992,3763492480381246578311063056042,257527913670236370182450859,16949807849846022768095921605087410016044854959,232516303317712100508142905697996661194662875520439674917509528842641037242036,1742405240112920153143686911639165210734262,10347234365578887395393148788915111472738120770668918545328458218837526332938908818918947525799609,232516304018746415701772974379753214348673046954396058735891343955570524597947,927965128758548607199779097153650015034580146392379070,2248670961509874850176664857702510758211271,2074446389646354356883417058697445433945800,1339498958034477301999706242413053505908425,18499667235662476670417514005671628,473913090099949039000694477,307093872184388356607848142,422944692965566178952020207589650541053321137890538509159659122385,5709682307679097937632533517984298397231263442,28383337807337099326955574200918190185555435088923822578373715265235889876,1904778086201602988246251741481911938229775747248827507352050896565255186634682140,28383337886331361686364337421496629142705474280904668881460081895005925261,2831217935271476087941829090266533215623206294230946806551155669119739581382438808,252571818856393613757007678943158775706,422944691886560608848267403765295284727379015396933021419464044446,5149866564129911779902911835788208761379969266000088990771335258517412,232516303964826514934696652156900430538536965846084732954620500379785334009789,15603942082168832894983637022444240393662395672724498988255489746930373646396643258314,232516303964826514934696652156900341313774776764984702743828470746719588364280,188998433740735858860720620128418036296662930160466467604048856612930226977072369309069308,70273740819808280753481084150550474824855242825064365373572940184022157836707352280767181223677931519]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 116188443364219531241462743607190099297041674359291712747966518082624156028364145907248213795222305273458241167490787279470712183076593126213066617234180847726306674401151258350200005396428305241146347442745050916230829284172242999778230821911460067279744471621971186401371447743295965351897359818086369979799383405952994161840641520592592445978943777582032602911622733045098525156830134884702993131355874423629061960480244172088686256675941033393365270255805665414284241564010706308090267402075729218268722563166457589985566583273761350682574743446784867758110281562724682315393698005721633355785712808287768894683356046063696555922541763457241533097085103784427955057791633805323763731288195389097133859331513406228947037304695498662408005147999750585750753355873009139805643423488309229577037904154202459485250158967703993731421186924556863228486248653991126326375546089183035624689384126721402917061642920229186498556200172463925994198164704146240352880250474723729012416541055563119102470695242715157630590706794009835145285799456534415668470709019283005310255255028197787055027280131034690855892916851988178752935547913236477642640158352746244502739689261432622737520640745534793977254285371306682473314062234126273427289195008488374506781052067171774052820076639037661331927874270800255110601536949566187748344150158322423791418885058214884998972821285091425174539817571698358013183622633794759661482759486034445726994045549723566974063949720056561712137922624438544213104881520198949304129766053732146094376529933141017204440183799307405369807664164749834356117076265027687248960940650731472474652438944955709577054605045544307367871361318755972629362281523631990854261003706717026987474888492529527085008226914032206282445087986723569418621261729869461545211314243300027454919149562655228972723550940151702734616653177215091965706830227842781210738373123397371993814482270875434858457629522146730286662925060553235620769635842496697146626672828506237469351637867495901325837748779906679019321068006739715086528721452475473724191245456113037810541057287435727171641699484060162344339093891838116070854354187246257578150110516893711356824912763056181179422584804031639469756363535784190714868073301319560200690274093073770607161752166713243774339241713258143190007600521973455896624747032770864366911912114094103818208133243774658745198159197863573754094405218913222775185149538929603686813411522380868865214897419399747256412775089430505478269900599046209829920111939569826384550225360174032408631113478378064855651169572778992230124311930845077262205723132084138234663065016568551406906971741000482152728887800049494923637967196620913336317100405469153436226246766346890315223605781627395395435355576302635794073119172649328935985178249065819829554005119662862577164477495087663299995755243140065218496556898040923424771035440568118618983710417545162148935109464442559447895778306511007705512275541043135523763821)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3464771154908248925835592037676089579139340321025663418930626825203767,5136157838143883123023565026177178435923108029715430305585938224296077,1904778086533655270114941252531605588920197832410111727305939933324418947878924537,422944693063535144626935840618605959980377527393627184517180469516,51628990852498394244984115032814995518278661987019968406794550,28383337896205996507792223443249871840893344333788806149376421249445441847,38633489348414040365392581855804751658854038234388926297644685807724700242624445758054333045946167708964948160834,232516856225858963534887750599034769828239238529834518501290857470327895535939,19960307762851802840660115499069765,85080734143368687593267697174912053575,259945322245334287285596490,232516303830008681048812925903777999891852251616887898996297129405855157891404,2822658041669001642295201640781,9456528756166478402540995267703257042950435152,252571494337888312805841401709893792082,270826833519922070271471957,4107749086650347867,422944691886560608848267349322110419578968051836033642346417402204,37487135018548069380446,2069085621009909318230795267792193962553695,1742394607262568984937386479623791860789602,307094609675629017053278564,33059159596418252714341,252573928226992393678359785033706680678,252573928385564779422494095605389603177,16994480126954909611442609055925945096745202027,22716853391916786698027702912463212,252571494337839955330280858405085032813,696981373615767788967370575634326090690928,15603905016934841675369123836393231502339135750389729319043567723417335452548515934577,257528356446190115055907186,72450228210301701258760147431847211380,473914123135642561435087223,2466271567593498765285663093112,307100217017585012958998905,19797810808792586675075819711541626,16530282385046878007677,2248733440337309546491374829143192973848961,3773394782471596190024020078978,85080896432356078045114555475004666245,422944692695736214819122514612602673464303316389027922688758165907,31436512846421143695764,210374344433155456847753621,1904773562521516656646296804628416023575240708526496939764927533857769953535373718,6302379023333599879551870541412133242505412033330625294743,51628990840509696046327997275676577422726174794518802029523352,36749967916137334845849,27747164064665387053466,26714002272551601189275,36750166096499361034652,27452034081501942362525,308310325320560923475390878,295004613916182279050867103,459410260233429169751372192,1257880076069948437562737537441,28383337892912175251635223157742720202154220052566015897459941351225209250,3169280050826692272139925959075,3169263123504034425896656482724,3464762926380929742019901378781580525063883663720260083559183286186405,51628990708808668072298267061193272061447633715445925466255782,3464762915934704507685006482496768676742838667950813772063116425605543,1257898205234768078945442574760,15416433952269241792575318232871337,10385802025136883935279261779669418,10304702155318301082759726601056683,10385831759876785952599403114967468,28383337879748540895375562798860190417740547034349746360401464931103191469,10385831768339709429784969992778158,10304702158946406058651975116927407,10142413171556249846133802480873904,28383337843539404889638010968815193102747624495855202755087864821116219825,232516303910896756005826487964832224185499181130502004671331755167927365448114,10385831735697826784416854743265715,83085918455395565346629861907813151157,85080895838114635157125884663571362230,1012801294009031453554744083802624527184311,1372160081785507831076795105509058462757304,253908023169185266345754480522927452601,83086648671663730686843616574586761658,83086648671663730686843616574586237371,253228319048569212391153742021470990780,696982702518977619131554366400334152905149,18421373885451976025779508284618478049950413246,51628990840523947605210509155270377771215108126236849273221568,153549960592523462425424322,422944691886560608848267409216459620266988195476946503156974399940,1257898212762012445133373878726,3464762926782394614695247421990391991791062077078097262141692015718856,4090226434055945436083524841930,28383337876454719026094624142043353247765815710730714353161741791755416012,10142324030199653918879105344385486,10142353727457689917378763070288336,7850815194895731525790035860021832720237736402,28383337887976867151003722504772807311573470140564686790066255644263887315,1012801294009031453555481953565572909150677,302264220266747311642554838,297428516934256595875508695,15612046167785894008101201097518173192289137121,139587233524107021248928040063355519183711330742754,3464771154908150705426596492728157212763301576687643218620539147825641,307093872292432967836316138,783580255382864086912412942237648461133387311582494172524981275552753349110513424942026598842928831706845828015621006923161272890972114007142911]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 14354771896421113881838557372989068799395350129646962855325722850387342259699321995363603664512451236961776828278897058142834461285193202960728819802685061075628226271996654932821581031484293285486206140691535990766492415998101738261758483113342832436179924277558616114799731020336402559916720150283077031974168221286853840511949205904858271679078866279848144201148581471063356170275184968053304013094224721745933510478331277544508631943745898718007930877048046918097846041884083876241671486414256744085802026951855758973230712279474202595191114139136062043887389422054115419904339726140031443714025242551172049504685946045579710959881530432898465580014083192275508034122594931073539737523046473116819800521347686433276049444960180696155155553110706460026940499276140298805475208171214111492445112774104961535315519355925090999497008355122997398819818788233642163038215789295966759452302097687423813805513761789351485098565693366136022702566697973869579087115014662371222925985490295600069893126272107467624283574348791298737301250870822887987927813044245284855204192601392239703507429315689856283379840183417157735456522932958835481509699010244108693280421531708867656862232865516423310213808310928716307278762225903245798324076461767316137473714660494291198392938269648911999660093945819618864551666777153803360808419022982853919935103536436380362945951223423264675382823027603664005489333685014212993863258376480646179675877584103598385134460789637895828799000305447540191321158350707396181007944700799449378436255094653878643518845965319968605530613492609091436252424799268327554765933259843424172747091846970291793120329813627986897713762793145650021989156950665239585744390418822641116321911127611333189932555363115804290869629824662222924055676977071445646419088834913947359300495370519707541316850025399032519110301643392950020300521272022531611947197028358481100721870426955928443076945582471030827614862746721196395167086654595505121677072164967597477147504822262778320999628301579733354171686023722781051302320314398414080680534364246298431273048426865625767569941208599312338320582816553295890234732581289525310023020892676606275482270993841557336427594297016350540699831494429080168024156382357392852384895620911027988578953088508641360325169118901105702887394400020465677171332116921799527880970481928205239511202199882307384268842980273506881882924209244085458143005882470655445114920983511193060082661678706009124741506666424783049081265400941970319436483865361020625520051028270857058744845920735048734108447571180963914922868969381772611362211034862998186062978074169373053355507466283607200590466681004909342799391096932691689332772811368969071095812292284414006482734817355051344537945183049909014690677116388277253290947048453214335033353752575958646694902770471397884531507968904393851868137729820864646035165980557359596985677784079495300385722154412443981514161066536415113788627051102865355522311581251831153009001008320914767051713404867192851935855483644366298477493411264151997186827168909417583713950957682609537749295558204327486327739770339691264562582195919800441825565913015441635154683198781988653117378195886459206997136595718751583599594886996556294747203770971618313)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [123632970460086847357846918158785360488,5620468419236390715034703530061179859747385973,3763488853160777663870545048184,1904773562521637976406298982507492025143132296864528306914828966433934919781495417,168830130227052852336455038968633471633,1882518859119158785916315984632025478990334596611284573318461637162533292306510511,1383059089333094675617965869313045866394414,6302367045960656255655273104940988454922628653536705950560,3138931044100571780500984018766552178211934074235711271784,2074446389646354356883417058697445433946985,28383337876451906590272039290423937879982618131311750520888169277086937991,2268149173217337386396398957448,9024387426292149115675112204876121785485342506050709402505,37192960029470453773195,253902020031534747629818932553803641741,15603904977130648378467554693521920021609211906415790774332809038917196573042490422158,232516303317708809499028263291028186833557660353784548601289111299565588231059,297428074212398826846368667,9343050673605217109264567979403348824337679015213107721131,1450497442339726747694649736355526582311040267136635516228468908829818864585459204154670887857,1399409925181498793290914674719799481512883,133743279568902400609722978309415515498429084447669,1904773562079265681644526822849713961244919936566585295289091838391074001341297591,1904778086202250036840094194381124040907433796111159062032269463624220939564004285,127827493537127978841994037570689139565760066408737876194919270679526761682711113628562374,232516856225862245704764132043581666158861601450076478659751720532820481717212,682505924576021995999739875097123380537307283223229415,28383405301008574915132340337351277607282910333257653266891381437323195377,168830292525998174800793555721491788786,127827189928372997849349846901384125453793149517023444145216527814432215533818053928072191]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3056102107677254019604160201357244596745641331647335594392574616126211212178510536049324983197603535698306922158730903117922335760006696203651307582326685115986520375286883590192532115710294851906216564172068166719104704733038682365289872149535442892105927660018183003016763612464153045765404715964419121249817757257487891663066641739785996788076900250952584775932677377204455390781225757817994408122902915295498605537111241447369788673960298057358158082612391925438795369119074132778407385996648762948317658058049476328442294377547147510036162947544015289520153884120656624001519549783300694831460486978388268214623620440797551534831693988026072209693928125203757233025088891414620487693667968469860671507830811328258438566802834597901805594118090790403012127225034486580938542355830950553000553684203680396786707892274933983609251626868600472427331268125732909237696809270468020362749326093017665303688127347875559275170091370505094015314381572855045648188947990211856667065169219421723892729356603664186801435649680763826414963071918703697127638586975714996540886517405197414440518297435788734283029018351059101717870270081432898232272157886754757427090240653925998770947065741964254966305909503746021611186255900392022534521255705350638037134653852858442967007045018564487670037669839811882730765863953627106335693325857066863432623623859399391407226468377021911008018157182463572285903791961885849367635243962350722073995146940153065125090450186578816420178237591569235157443849664012080420763230981759284628635752244706310729118012729975735334487447894640284105461569258978799675031181332187192500916927180129892273009630991660339966532363882203441693378652548005422165101472807541611037479131370465995484207076676125939037233297311394909342998613538962920760105312346410815418030134523458438535400523231029785718198907588163695493161312560472892347933914201893411619419805915872998468075819361208205874586533662008729821408149238056733105411498949182960561803822971279828575713909548237746460499262914793937030733239199937512633712693592598201355518350490307839004537172258627198780500231657409931708835175946045239523978353382907560393074120288921452687683070702784015845562068009502053740081559228798585696989843800267023358887198692871816324814135445352348990413848186789634575554617420693206723639819624964356725628631881347602428550748647293516179535045729090855226837532946190746356043700573802939084360212032222958523090304018388219064369039150241675388558908815113673854394091627506995855103298366599312826570680550447038525081797402034884795630213127392664475360287374095711029435525652464435700461791237189514695599260009556819650512328931200435239489693334056733983479083358489475241664341516522569818101962500273481240507134108088662646939382107998333337744376183275525771555095909824847210795221416993449086336176723846309723846454372084381942792251442080842451614975636)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [232516856225860600200206810837539511189679044099561592403571803910757940114448,1904773562520977451130935562547698514653612693324161581286922867622301523008992278,2228558065830566662230917297304,3464771154907071810605433241167354452367800917473853520259408542479574,2545505778867886793487928964342,220049294332229100688913659,232516303856948881661275711225939155441250626851133357446574593871701567517954,5709682307678935569416980552341538448230757637,11329998253830467036807228080120776327254947083,127827493537130698130701747976143123925941735947602499424405989844327607662836422571635992,3464771154908273305069865763836825880200955047759920413370131843823072,1904778086202250110889004575451300509788650625891325739802893584042660422847739386,215364093149469011549394316319461359792337037364493592203752471360840755549291983577986559]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 235707949108482588899480409067336945940947033775453516451209735233983692190539604474496868486329361568548269502548331720964156800084671192190450964791109991171514080139726226253815068396725700398318312861444800644107840531647926924857270102331107338084065058409699571977432560418666940995336162969148297999715815543469315594153792087267178316768768287278502840563630546824998701282074434190009748056902036913465998634114482458584644119515116878904675633286680531871048581258192991163799679363850864663319982207583088506633320478192220970831472050128124330561193134234463330147694050072427682818025132341939234927453409427620520150305548851388194573438091620474809704228831320359318870171894075524613039516498887802531450719266579834833466671212346832372631813756546134898725422955339420138439808199221428856720956998717055582723826206544568594032655510292173698357825791552995742080797407822408053385648276068321132190363809698959390049834700096770896365090349018567991774235805458233384386106210888518596788341107356957143233203495622438175786530281696702439818047317396582578519264246877984420846076768793325574767281709594219753709675301491053483213318310683608059434455044540802180176072830276957454508502880528126840720999172350517139274091305411380612571070525632782118984617153804852038899978760605981960678450523666067695563191325529616146953833327709938311288296847162004881608542434669222364602640435137928285817169776967449061536610079628691230336742337583973794178960534674117458838325110745619211821736443812929276512083768728203812080015771033071595138214916169059828638155813067508871251411383403033482064584025178681576663809416686665273669630653497619166267734009297022487627706590259117248297657382478090306075808408421132787541432491706095654651080977714037170644551359228216401159911746446701099125707433613216768314398039211845919739350676771328464202614733173218100309524122437492603863151607111784896617099094622986578336089269025065566705601051541736431952197637269283956992252674761714928784074386598237207427848867240705408726569187457326763990812256233782192832858271798047917370267809859090624088284078032775211847955492504179189931007737610559542551867097246053533035439256980015203602561623679932094455415007951936921238792991747868682396549277884195642612487323740242103572316129161060195112322318972272913475566060624447352633333714856455125215068069127450962814744262819356420541711132138364786382435167780816843194208682365319186985011150634572204931414631824985935455984032801319994752738753782733917472620283107670210021197035461210704729407371884706516309292834539744979511369700521622878244899094484135329759978090000594022826823464235536195282688095740126110160797899448022166025464100209499431067759158844982010950723556618452975981488125901015440)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1904778086533655266823128472701637506669927256255971840088580329990602066072876560,232516303964828160439253973362942630120092309210230563274544518694792961373801,3464771154907071810605433241167354452367800917481970195744828871849724,3464762925777347160316232190779479573274113401280439034062719293503233,116930836563863163521875233320965544457784815531790,286550102550648480237827855,2476177510334555939558418134846,117296657988123789618785462656261357629570504636248,28383337807337099326955573104568927509480272844241194184234999144357214061,15603905020558314233699879988913027840684890787508825590696239602699199157158363969398,28383337807337099326955573104390494323308507671800799132002723964411361269,28383337896204590535083211442086451128367850343433134785733705642613323773,718423790866827383181030275517016972495849221294667775]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 782840959618802445140459005631882936378967056857045544974010861793934680426399860667830557771949660573709870029011820632107594522094009802938558335798747403780123517814241487441022037552088149782806937879583808636483477130939772772886601011233621936733251092182118938258288341810108914787118891743969145881927823041809289251637586693532505540199106871615113846338591899276575026336678754451845976384249803301000062973159896075081973239372714216639255724361376128137904373504919646755030273437548623823114539534443333750639718816424708938698407181636550173335499003519598733931226075670042402730240138852151451197411586213797124681984049180370024415319672322086641825397809816155173603649807026746460856235594974684095103871252013385353630199288695865677122092289756603267031503294396438933727621518640942298071989104117979071392842019917069818497832647220723139284808164611831903062597389345522307608425914101309803302949762091854166804183245928510767335452968462443980016602459635619599169114699254599201443758776824193246080634699617652478062713742985199056500971504780220111940714102422050049981192501371993311922733369147735940652663034710485586897391956867519579941000867296318532898176757175052756633136591383572261288390823190200352859624146073482539375286142240598210309890926758320329324466392874170442403466818796522389624336988147729119464780759679422701994063552261907395721259429228790973073219662184005805950368419253735166284172517586134545398681678361388818188067804000197388008094677374050376585991524386824114778162047713660006204062387168655299561324227714002010727386097609436257568740317787969291162726649502773289937485517789509438793260866401438609966123349154242480327457003723886755997981823624431528039358630046492667659368559710456916061831169300037519532818242006700971437894071606487555498482212266898488043401722374737448696070438468395446803775813694052107165264809793816961978037233378626071629714421737118815688111015495937609234729974921613873914481703435697492989248386979250770891917691446925862873481733716296086024442379406206006853897574227610257729073840535926760998105876984541665776173003736573526394819291391480764378917805875834759134159471858976836395089819669991559779850203873897589175060836858473015884271113319604867831922461762862853895473918464592455924600166362712054270679997067438414652673427314657196320946876854118975379631226933186989333821564192351730272695111484864361479742483648847331097621452035152468662028922925044661873924682666568123781738476305288125880830249153883590310501874151983771804579322605311539266055511434019835086998875936609250289719568691178551764799064741098566422276354793015066901074545583457326452676021334639754271524251961868863571433624648841942657101047798873671245661850007922396676054323089088034949649806284499105953823382712222957)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2377064925607706072445066197058,270826244791447953365317700,2377064922360935000284109256806,26860891458071700486251,28558900523671824005096063351306381,2727453749302971867924244102154047145100192127763095920372560773905763211852920986,51628990708808668072298265731965276276539877577231464313829696,2297877871589706013921539569985,1742405240761719575972997608223696420354370,85080734004733911041550745019358296391,1904773556778643600887152672549062502637843250294896334757422978257291079193934152,10385831787687245000189298854508984,51628990708808668072298265731965276276539877577224867244063179,51628990708808668072298265731965276309181613567394512574003663,51629113479063984909734625237693654433699183535068914308266478,1904778990828028168780314675273433862687103203567886878919235640127258835192560127]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2732222375419029293919707986218895934180415628580612993685254833596620627197828495152146603719588403030400186934906404576694051325686586226459857176446738582253394335142928694680929000922496734267875742180093344187399843579392331623168326646584683772441128342094809184180178990830329612887083085310863032119129310168580973740543993085982879328669241386222402720490827371056324725361559516397599286638809392339282138564179746515144456887464873994097494852984320554402579596865604423816975759647997444542458925654821543960541279501912804620616152762200482581413606031691980707074812620397283898913238511358345185602606095772536404165475640900980157763289138167892298651386528078953336047867987256636076745646647835881228509105864618852446392203012262051035024434445042480130229213665974963222274570421019282680513785959990687219506736401960334573320804284995767558461339275539356959975982624795516403049018089739077191275871271761357506438360732681171334591998928754670921311639521229754306527773135428154373388568447672535137900825127294131901772924033023787619977027640074505166809515199225452675866895751759166406763410566661744756922743149222249503848322610035600520766773483174693465601731358851296387192822709326838801829962058776634022920814338566587260682090566266862685090034779349073962725161887461262207273394865666309422236634324116801838526749390241682710283695047942522641677627042540066050111206555791203872748642933297260591403168337600836141983737214934283599309953886055337168371044024907922855437888833074407903099669776600957046795409176585046060162085245084694905724222076065773406938150418644838480543609332571213230267114975178690412739870005882354415689261782591691949634275209057315871684936180788070616262843078065074001651775378597714776061691442401307611018728760627786910319989992873842505995748354897900198641046553294281723202232213097675422204365064445328576495901414383090090649007427391346664993444667870741433117318202807222546284744952659776352461481574226300332759399783111732871972067110943469592377940940299252428285956604411946023850083094439225783579843317350323539088354012936643590815950269135927068550977372342902879366680554613698979791071379097419542989040676306857840623094935788088311990395742974964011309318842289151728212527942556901485854382931158825267104823026145748606413137926800737528185912526272149266564273378477490845439230183969082273573017605201557254697447073427856586486025475507642105774670284900033372148840825668583765412698784764816727371131758730887054417253185357045774710707166904447687353503670904329128092934698152100580149347213168518734029451891548025790701008372094089902494501390147738746490299622876347330128166350179070000958297171175145970775082338524694460417825623172652711894294384306693660966595388460035807544893926037950223390283736314968048825748373055938020887140142805176418755329147752)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6302367029883870614294221891109042514226059274559287114248,3109852884902137712962876291593,2248670961509864946656350574660313175964177,769331914433307248656429109907863504932148649357392402,696982702600533162113296851814684260579860,10705348698578886411995915312805562163590609430,36749859820935689583132,1904773561417048541280396484587816472735403464293096142627585370441524957896260125,28383337807337099326955566891268767157437613987385559727846098665107241504,308310325320560923475491362,3109856504005696956998245333539,3464762923970449178703909252009209029837974906583969376446479745333810,180784176036588914836150370941794531892,276871759909884330202282550,162184396035038551722666573627296856635,2727453749302971867924244102154047145100192127763095920372560773905763215611279933,10385851615281973592885236000537150,422945697620635855204852063532297973186154324723455173969652398663,1941308821377711254501098437214,20203142045896517683165678238186093,2074519502297913808192951903103863506025077,3525793483662492838916586093175,336095397918854265183124089,295005647204103772118825596,295005056854223827994557054,1047160339954177148890881911117354960365869414219555309634706345585365776294177709135808609026,6302382016489488296672656870605559582609222532640374733589,210375525024800369421007638,1372170715609474110403778335965542047693671,70455412472758985807693058785398700904,287752387290192793134283625,30911660040108546434440618560207722,15603927260781852284213174821322366805419797138103001837715355506632362284012182354799,2069085621009077348776968584234575009332144,224887063646023873126513586,220046933004872477789666227,220049884628039459394698164,51628990843502851399581686451021879274286246883381334787406774,2297893584083135722607916268472,167502768866715606147261295601824971705,1904773560864854893896557139885922613492971423262168052144231895466434207331302331,28383351381112830746296635208426812484708028019783374426219268040739961790,1904773561196138718542504201682790894882235976543287747292587486566419071039880129,1047162827056144991980345733230313365026541637332362941800393977621159620126905128077679836131,151546921076557315087465407751392017380,379621155166037741365804005,3070244840157410102094338931686,253903156500141167429844377892826790891,51628990840523215204104029246783513302501140681843717807455212,307098446130153936842046445,27451853933117726178291,1904778086202250096079463559560446130393922533704353308813555108551749763460938743,168831428420178650098380066081845197816,422944692793815929434539401542884585216675906702157432404570979324,14273783725675814057300655400332481297575230463]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2301656528380470427983744642879931820505019856233205858774581338710610657965616424721020301876627113416683994439108538699833238561600767247269146623505872355864650709232286827275391932977472468781334492581640782358079791538913385866953796669277004935647657036660955612406702723129509163701901288693758468869693316759621936870706076427562081909962293322639965443396359057083582340365166349223523001106914901489952810825393015013501256145824799962528935480522300392190554099146915629734341706418173061464543789565288731707781020782602173493668454503887887631978010294701482939532369382174419327515076646800260501455739780034209306521344199202434729512401174753302502383336781509333397045106982678614477952787410148439845162464423307928307950686947235481740508372147560241039892074356234682846960460466127839952964781835276847130014849419330225874057607517313618986755406637248415233986893002867629079591268848335625968288069583783469185527907698337830872758953136052558564502092420879649622038141920791753532694835653376005730002908919331498162419170556718127626459279443196682258588744439086569786783495999703022940000108155500696965533217271030335547071337549834163085401022891436804514194689757305046677177575147314447274401677375777416510735099065685726645394102017499195307764008840767057979928379712929128867528352755502876489228985232477064275345028675197903710183451846484905768515529786864293738360759411583138478009215969301710218666388573163020577827730901687862655681993283379276105964352379486036796278793619800057118175533475819012245242119429688845521330397664232090099215021584778203732737035780386553850183212963620416454859642975469654332812159521925825016155048068736717802663658958747687981409994543501580680627783366516433949871669385860151529760583340413806874321462139003834256888020834201510686192770138964049044326818101445381975314323868469676120884793338011641879664426966736577287770506927118844760726144323160654250118497452650019558088365989472077173680929769423641807614229196266548800742348489486215710895944743869701136043495317058717570040312768465395388705780020991990640003343339944583895610579599453804131227705641320411497719611715331692986875831760762593759642598907264917743055053385304430207658975704044067432580984670055052342038359807651505727235822562174225426745720291424242745575805808712179877129181496826740184749337729234417374332311845013329497100479970198339788349609158295896918269823027508200327708148786366223638325958199826460621105584289455506326085409586056299383133325717319085018059921501957987644612405426552273519625290623598256753732895278286314217546738374787482364578878893326307992002099887004084323535742558555992518924943609148372486698661318807262911390151771390956440891163503757300194567704490072013108347627147336607452524470234431028349108330838401094924074330620837075311714533437131970626791558256974963644376741755929162339372224760238318732850177587520645297472029577336769924944594689936650186643634118875075193131195180741837604)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [15603942082163531679716585476814859452431659646128145079593871910385270919589769690244,28383337861639955020177264108824745600188464670235674260220877740046204042,1904778086202250109243500018136081144027814031709560859906826509182980682614226074,1904778086202088277160091339585209060309393569271878436399301660497596123135786158,1742405908783489147590041849003479107812529,1372180684819442497272825006425504413007160,232516966653782402794539561307803886774977023167179491607599819426825489005912,1822459324789465032247671536991,51628990708808668072298256427125887156324004356363679710494055,85080734054267234994841383487504137576,24340010752750362258767647353650538,232516303978270287168010911507982878302017534143360039747039552234816866794860,1633476332651908212040352438488915151601005,232516303843470553832257712534647802866923368864740515631468531042242985377134,824300440224412052424041050538487478253944760852406544024096932643201558286229468733470618217074007358833,83085918475215905487503445102160297330,3464762925577558910353962159151444379821276303011775670078022391610744,159522451330302317230174187641269304723,11748975857905141881553567821745619212339171623690146612337461376810535967571839960884988498328985,26861197856780138102173,28383337859994450462850071390275649273772993319942995357748812240856726957,19797731541939723078021076520549806,257528946796050267701951920,1904773556778643600887152672549054097754445287750599299803049423722594559743638962,28383337886328951279297948936083288967672363517558859672645030329860406779,8578337504905530126209509872075183435712911841354838336532447240336429234135979243109266582584831]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 77840841487822942642212963040052982642256612682378872267356783371116819676620948727782427714132692018073578297263963911198131532111198138809537641349805498934839348375582205956642287271943680748482491221384987504200058971630694394625287927054395761682315068145036740646359939080333656260261973053359445492074556063016573411886534604801718399931671319168833574984425980502988504565679134624842278665720584531543971446306969881277585393454793351358964647372713857873734784472297271923759039004652539431144789290599454636025649355777272930642721124225459172114302971090293051709311637846329350013197704679226297369363797628465354995825389290101829582570241505062794278149079876653548038731997447536233206856744799084862955962932991517874624248029324291398773872999493166931371893810596207249188771990497362629110342740680405579402760356297564984821803130789362533282586944317578150076010179985572913826236643948728745975278760127046036311201729894840973556456883744878381255954485998368087139373345079984981464150622508380985258852326197499762998891921654491348574230848981392742182794941553710405634151054987030319482243857692396387340768190451670020400179107801165130049558040984149477674699537211604141251349173502296672364939420932416316493287936168576495280312620108737039692365608518352629520731209905634562705102412920773243467943677986813392736437750506292624817054478275204546823126009496650681163128454625447459029504111339946770790698770500015986282217698229643699127709177682050577803554242994201158014468199474831830321466327254867252756645910485127957166308878420326293895959293638543989214939671596351024323960858471529923423221482596505791754649324304939466381247711918829890541091422934716689985230903517044807761491554388999162190958133761966389873870033103946427477628326509340755874361013549024088663887363057778664288216401508613586292887710034581239628368147796212676129066344298406534836646790196038528874072112212738597014137393306555206398761543859125694225401512356729621762879343984122711150502216932590512256184225732658488461910658575534716482356952111145792178016697365394037040730110451618292184247474497286217752318894601654029619005798284828147634828737944327778175683895270536819727185407977548319082214325430438737617421641120335430636673703824246524436484220381538608004809122747224112889794332381178336312623914906353541315808047700515926681908716770090887416019020541847649422043879647434770610240184324676073496238476047431209226367790445873802094990849706860263209407899215424788015428536584531385156716672217652846629016909824724957968701673828475444896107631229991741620023689729610898506201802237189569820638477799491516260524101374103013300653491896230102921052265366191316603234438093426715745944059158378628419349642104897934444652473748710500358343696861317634264494405780127715753903868102522732670687525237688078)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [680636519618447659082907559281480765587047,3464771154908248916855759041420855661061079732290051263436091550514795,257528356446190116398087790,256321348637542010306772591,1257898212318335824243342098053,290169057905317204532706954,6302367029883870614294220755264356671350397780952630607518,2416739461273719729719708139168,167498306201748623884525999875978084001,8578353805171987105327200986086801039136103715830623038339344640176329821303755863892409891864283,92815345717157254203289247079994258229506331295472,15603904977130648378467554693570995799339054890207561259023938116192593826003324681988,2080014525801965721247528984259043729522437,28383337807337099375998426490946136983298477943332237363628149895167131406,232516856225860607632442397081010601677612612862838165573394123633124143185768,8578353805171987342474827719176213154145780842204691234134648818400058348515234020906597656477612,10421352848180978212683164425129429771541945167166034198455,29856974723800339592255804840263608,3464771154908248895890152410868999454667346764316333805286800824909754,3783299521305122776650426040253,3464762915934704507685006571699746147551923136324883582884127680937930,66506085854858568466018935173154101585875724845003,422944691886560608848267332984568312070364989618334998293501198284,2387028896198043255503705391054,301056326834233094724370391,28383378341061706897237013296551726064319211120629782225928298684639789055]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1710332117935208303458774057787430006342151653035865963531485122034770861944199078096212711736629094294286153262957261714174222695210586511821589422408730869467302760063908146584934519253785288728293740654826943785497067498623881684416389247152803803923066063377150336547156037517928128796197451849531914227919287130488674671140434535559283787235007727781488224590395299220698352198558867470865657173916319392127649857713488689961442936960563433233568102828142893319454303235912568562315006311327801625955451260203879027875427922814083715641139183981768516786334393195766711954578128443832867434000853225361095207751556358222228275112493883633955231453951209067775018100385590889357602045385160195787750458991163572819513628860804596383211738254387200196973692108748873527009396479002698463082337342254481529134490531814946647581000093581236223345508246179353843602965406202841105625651009958319844544964373242776434936989731562405310005741088719048920789070422303384663574461370441796184021900645227480925062560323603004775791293888428112141534587597698150354922410051473197070593080870774677892764539706972742875069777681214392074160650718040350788014392412482700690864786901176901946060416153036412414488357499031546428698960691770761113467835913415484521548631892182582852386943611689493790660957996533319229149670919019990118535491427992390079985051670882575494536280820612237114314909184421715691212459303128221424958994869595767364636852723215179121453142427474378639545158280621168045658359853183709060873369216850791244983783757034567880956838117126489973558768518016710230946395710625792357983082517829273591789804869541257123960771336125204919729176119368192230751757286634640431183931875258655064867282649117620887679142034038225659551019425522855027508810784302828455206325517984001174411154503070883324390907414269796118678503044045549851710466688697195158093104777819965535481252834233650609241503510313597996107030346997651961443077938447440455118035351133624613716629708950164063717638870459570497804845389026607374865514849119598306244378582988416105347201716847768235400026156767757823792610828539502474917804610009696657128043255350795699630281297386016444292683111742885015342880210190912370430264783478778738159971732371640260530022251233604179536934748359884780230301168349195044610675897591370052615533712641013853265415251786254714220153393391141611835857690086216363195134881849443106914710260016337440849837252962759904699956308647842825388399414546041953426830654696341991090832838764738748757739445972757360404755363935923139934870024241486655427337178427382607981632333444877743249844888535817323844066057390978366260429269974539095472879718577918514771883996653219230480500801969552081085837876811026739090327028868343451075301280790435794342420658417592008833417755553490178205773211320131496544743273250126148584808526301833817970212343273294290958198910)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [20447115340175244891023092877508610,291384920277302867188105223,261154690966963866065616924,383170292175554483747653374970550822780598038802743336,422944691886560608848267371098188060594657637002404024570214269104,2387025266911773189790659461297,3179181153289912545830119588018,301058836564314606005338291,23041778053987071111786897221501109,2386991415808124235677608493238,2139382854588404916955612627127,1682719543641858161529252544839138433522076832020675356010223356291460217318363872164022337726,252573928345834637301749856926650253503,84416119897888222538150001747999342786,422944691886560608848267316651015267584606243687349289584818045123,301049243176385011509772485,167502525319324692124102191981284442312,76335785846701391150623995980718752465194507639086462175985867,25475944480814817207829395441795277,696981373615817341632513648589788972859598,2822658050523853139839573475536,114733454310287781233566183637665365503833002557650,680645825918269281786622906979010084651219,23319422840687685451989,379619974628471217819828438,388082455365773622042771671,85080734143383199721626390246577946841,148890736249331131878058449625684951258,270825064560115206143394012,252571494337839955330280902384207970527,188998433740696054667423721850485514753904618947654440133562500864230782766286539261395173,2971186667128732985183248466151,2466271569954772120498770591976,301050276248127125394178281,696982703574227463913890872693261050298602,3109856503562993133414639059180,2495990595001978371718526419182,220049883060782391560126704,31584104822205691117813,1904773556778643600887152672549062137485463146961747674933862238563265097944187129,691536856232048340511687632346929394368762,3464762923366940093927746777482877299939847778778734377864953578045721,28383337873165919990701497092475114483664659611992470087547881548332056876,51628990807584987160537416334302806124840762254333806375780709,28383337892908759968777904765416315473826986693367720730538926847143362921,232516856225860607833309664586736549953784685385329983587181087731132534800747,1047160336979183792262399656345063538028517276185077134779275320605877409403388770618032996741,257527913670269359289581958,85080896432393559910628975008767984009,232516303654714724856689588400824567906219085469917331213993077867347025248651,232516856225781614776153777042213458777351792847836563708900181121748878410211,422944693063535144626935840619271628663569376397532762819770892778,3464762925778229895708164608566411799662248504252536703419810170454524,38633452652437004910144195294787193925796693861747463012331137332488343376138953232388212798751023868134107824639]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3803977011572267218531276051622591891882580908522523216077875812865306217549664963159608629879676368739662327272195034725846418078891714317069214176808499404066214558388884581204498364611913474278995696207683287619124253742258175159438898007355516064183049990227280523957754793894267176324081354253448215847073565298301042577185301898244342662953662535051746486768834814183211377671543691749366495870575083512652650149517449366673445342577085083794255167674791282397303324461779352193111993276100099466453504545880805828045525069820825035702204268482047550216349316558993676166336832646266802018536031487884552457873095264537434654043032287645420810344621134777795612235715194088629385114333450895696265446507443375990169914826546418093325494991548307658261822994914660363322173873159123746812212794021211512637424218658681131772385126554770431152598121304681821501757976954802039351784485357007713512884980024608523186235795367256691694297686681575204207611842728195728201786098409221998459290204561256833939092917132783092816394878608530533982226000202868585185928088959414194908058531522987866970197263224193540188015776097777060651212324128181645824649102654708928055602902258784636936287742488504202597285024858850887843432578041607133842087889227867712372965122077878914730768870959765663751150451266311350612991904954508905212234061394350611132780390872510520806766764065428930777949824186639452199879536138149791317426227931113567736609771762571402781192753010575593631653777376922914313814209109711196369109886260173388100069031452359474490466079416490323697893930857618897785699831162744651971871529473278676354814200832683528408069614557019191851834711355061803521151717772959743221105674415716978402124343618885423545167526141308689938832868592628390716413578726785904820214008565409117953621421526174327317935760891744608770110495245809468613118248202360106149221638207986366187019928411326285572425468126422852171912331006188066813970656856492811647439417570326424016042562623291592686352395778570838792695172869021552690825570904187155493774074340583668496669954859246567731900457969883192541250091169943602104386458799044191108698976741671384363726703030730491949396274106275574231921535194092045936788391873791740483626481112279138942060013694818099788733373469805556727896078863270129915361147775853218199165883705233313635742205340784117397206022199617565994853886741557289405092934349259060317232976749894878084292614151141842349521899225919556035554749837083958950518264485827123096616718066595097167550518423115293845828229514532095187580597162959600403467116231913875913419359732692253767715270047869934484445106420634625881340247475319930762036206253785738287399804506190802167054479341226530713797277510757417778269852621071383596426706741253777537298133466514839942958917791092021464633595436676540777487045876574108753248925687114167341443587203964871635781165810651088076939216069971173110530743760275715690648175649524029335107503508441305414234573627840847785057228149140483671206407826491958965964270602)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [26043881735236867899202532417651252,696981373615817339209939120385329359110710,1267801728500530170732697535032,680629209026759825809280760204071692911165,2228535090779595582482363761215,51629088959148850213288923475248027125281554287519442278466112,3109858921119466405711731147329,85080734083956028926662957472991429187,232516303317705518088179109814196129614625482136463804406460121015099105133124,51628990708808668072298263073509284740558793579395021188022854,51628990708808668072298263073509284740558793579395021188022856,212686865177167964631703080961911341641,6302367029883870614294220755264356671350397752365328286282,459410260233473144847778394,25962722369331634563323470496055929,769331912827620924596462464791067656865412902623101685,422944692990086112356022381369938015541749670562543321318477972217,51628990819557608573552173039659484805550305979484682731832058,51628990708808668072298263073996062537195771859759092435174139,51628990708808668072298260414809676440665337406912289389331196,304677644146914148392289021,30107896884559181431550,304684728561435147316413183,28383337879740505199756374190944395569087552392727094686807037449138520832,275659882268902548737278721,34535655960183509009154,290170534095326230542205699,290170534095339424681739012,28383337879740505150704543896224487893096262745338531174750812161079952133,422944692989975359761677814825677751370920223996888452092973204230,422944691886560608848267414660977166374477377164608471345379853063,51628990708808668072298260415377811690534812688753393864196872,422944691886560608848267371102176312519191847810736440672647037705,422944693088189780983275121803701583673777678192834785872607888138,422944693088055073280790062353669551706951537451839404937833267979,422944691886560608848267414664965905156070238127295401974410691340,422944693088055073280790062353670038484782025091929579671864132365,422944693088189772214265297818284074451668681895136667937012630286,422944693088189783175527577800055960979304927267259315356506702607,422944692990104080057151727490414411643083084545986971353161319184,51629088959135331189339141432070904191364619033697455866561297,422944691886569589775873436329207300160289986432056067670542304018,422944691886569589775873436329208030475588522606436962759483507475,422944691886560608848267403773271220916639087913410175303236371220,422944692205337641742038079925302822852757075747349364503116432149,422944691886560608848267300310149927926316200124272746322503582486,3464762915934704507685006660902724945317076321345043564230767087731479,232516303317705517686420003973274543467677672469689934613682262739822768702232,3464762923366940093927746777444753045880559526960889749612745251013401,167502525477800362327216208232658158362,5500252064790617078720919345052301513365916466248883986068776932000539,5351972358121288559850250762073693544660912171924910837422707075629852,646734920017942783234975186999469517006014574854872984495818162973,640152901788657959066355310269240114986083631392338665042423726878,673062992935082079909454693920387125085738348705010262309395907359,653316938247227607403595063729698919025945518317407303949212599072,422944693235285394144416646660719617752509910121742858016634356513,37192960029468032156450,290166990302589734903628579,35421856179289668895524,37192905966481294410533,203109130884984923456029478,232516303317705517686420003973274543489458402408552217286367671641598650139431,51628990708808668072298260414809597206455242565449756443591464,232516303317705517686420003973274543489466378750290601583350612921916666594089,51628990708808668072298260414809597206455242565449756443591466,3464762925778401592080885730806050731231850401668785299925108442186539,232516303317705517686420003973274543505799932362495647829002172123512803607340,307094609207254655270568749,1372160081785507831076795105491464125596462,232516303317705517686420003973274543489441784462248500226090976672655578645295,3464762926379948932901125796897480459216939421816802326883938243363634,232516303856914324860319386860826868788535199289946004653678307312452982719283,151546921036939606610116493107076186933,1904773556778643600887152672549065060533366528400706820732516622312761000603861814,232516303317705517686420003973274543489450425985832787279357688500787159155511,2495990595001978371716375036728,290166990302589734903628601,20447115340175244891023090726126394,1904773556778643600887152672549065059551954050634203146166210497959214429698671419,1904773556778643600887152672549065060577940793549552791800360201762258215894958908,270825063190952745406743357,3169277630613869799247730164549,769331912827620924596462464791067657117669460290749307,3464771155711938597385205387862292462162730173290890679473431924097929,20609394410743802832889489194435473,28383405305946696334315824521251488261661177891937415562971518592122536879,92816059547863381310082895799234835744239026586547,2466273990020272877568820822964,696969406425897053925368457537443566371766,19797454239743702809986264134239165,422945697620492164380546049935887492081755829531020756289063928803,25962752094399687247816815367078897,422945697620492165111475280024060660507368897431002200392143389682,528258592013586203516654842226145826490581474078038684565725168633,127827493559367302723901295326703854453595929548735685394566700154648604537534936779768831]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 27457563384491152818593048080154899897015292524913323076694264906168620283593632958113716674969494457243085618650922367836926543339313356435212186238459043012730230324179945365439237014125664565984846776455898300450836097342615486368333401163724697616643390654058234512655869668223923208598208266060108577764304552205021998810617200219787421181023560063013935940459058916110211787364455703847141810708135150946694114416769376706995317036279307330833834347385480159882379350382066391922667020537081458443942775113486694507500818411236063450128668162276628722622787932544608250434528989244223676538243754416616042828336556639051350177802271103620454019140559166928585207800497655346988186325552496875885129555304185755427176459105342810326204753305534270243655336794316479966510106878758287866403132336563532149793784036325248260689870119383934163438358147289953226464024386682587853862503384795493357042473229293668398859165840352512134039849916701032785233276972151050741689978910854658703249393379931826578833648356438379237194492006069932484370255383237446395325153442046367615908114666576105042045697155075240526993660573280300231550144460289653122607749207942162780160775222975997506668365659650185438177361301857490584768623145761183540874181363391353809740564555988228878337672489960508953817663853438050516448010311442488484205609453777964721028250500215897641162560121458556092358471262289979887164371586927579804199538206502003236812030777751929878429324301004588567814330976376601855549524798897742046816555056007141959736467021149943301011200281745712606540800311975554650054735842766918172446449554992300346565438887083586434971391908869497985029180232147327478797128319764231511545036401255096678431579416583600770623249885388739473138869147012703416647577508313352060476127496075027771319518499953688662607028192886247189088570316622387350230387878627502060010660818241498581896289412376608969670890789314901365506832819022105854778328212346776138791020468223079208356399295301755188644295762194989732452002751288663391548262225159387117539079338001537364375359677608063558025057583785475812008940089506950144723061612262784786707982630736488298321183134497965716648925829469843590807585834852884439080207670457193028727441371473252444292741415901176713184852579535113054572652132677742214896653405038548810718588197846364102472912102817550043210226423187725000005609799361117603167362907051717551732588128645292587392272969443378518984102749024699916821390731038318338683704951508968422116209589479610263162204451568954053762161570486515416945770584339834094472061186556309433341296213257419233742826353574633694187696314753794789017656034015429694106561716131668984695292536269045458819033798245376911119496680810490267683921029078160093641727806931092810499801175537020782176793891053906417766039152690373624006837775815211250707470578023122776486363385950656986733829028908928090959087828114981445772514736523531103127697230867168398936256827015562220533357317205471985553015581893191479508699730291387923587508257125440421812731221226647637606445228848301162859511640297421694396473829091903885740023203501282771489403357673924849261361070811520726436239314571235575073753885844559988607259825390747944)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [51629113479063984909734625236314391123261209659548430821671951,28383337807337099326955566891268865169394247068218109040504292857939641360,232516303317705517686420003973274543489458402246292941666670585828788656849937,653316938247227607403595063729698919025990255361819490667895637011,659898956476512431572214940459928321045921198824353810121290073109,651671433689906401361440094547141568521012355789832237273989432342,646734920017942783234975186999469517006064148192931497683943605271,671417488377760873867299724737829774580813651462329798821380277272,78947133791252781156613182006771181275154315018976457774777369,28383337807337099326955566891268865172053027508992778496665102156676121626,28383337807337099326955566891268865172054001312291332905872625943180133403,651671433689906401361440094547141568550739839627922460846800684060,28383337807337099326955566891268865176706867204982048837854863740269151262,232516303317705517686420003973274543522139468798914406826814213139052530418719,28383337807337099326955566891268865172050999208611291443924454238805476384,232516303317705517686420003973274543402336810826076755717303715135351886595105,232516303317705517686420003973274543527580663275091893530317407413087897568290,156175100137650136285168493472795265732518023625945185222319042728056237952981935745483811,127827189572654271516406208049934513919497468655751604630983122043539764903276247792632869,35421009621313155253287,25962752094406770851597513261073449,210377886208024209373021226,422944691886560608848267381989217643989052081544110748212589937707,957902528386897699048327607401927738803970245607212078,232516303803047088877104958916391766669798084639719307047697168042925314982968,51629113479063984909734625236314123727003059337184578498217017,23041896886558697577210145881343034,162184314865784846490311425783475127358,703364615022902255043351505578718958484219784265418609982974898269122635084668007313786627851125150106690,232516303317705517686420003973274543467684319989051000999182602223751317603396,208713946784002256839533280177427563590,28383337807337099326955566891268865169394247068218109926056116781583352904,5338492384787713239952917254530183729324202566244162277069123497149514,3109834742898240070094595474508,3070233960267827496788071072846,1399382006038367539686694254942374180340822,232516303317705517686420003973274543467683654888096989295783828525273086837847,83085512609118574784933910580807910488,1383048447557819633495620414372115571852377,422945697718742504562687040604929699871713662860675091450624394363,25962752021863400093065534578934908,51628990807584987160537416333004702200855777178290259781141630,208709404108663928417818742109026305155,81853548219260145256763629855799664819027022169221,33059411797997385598088,270826244899466171747714186,270824178864266266725860494,270826244899602522196100239,205410100542219013858551336039933890810800394533773847169216718297297389737299798733374685,422944693235321312008655690930837878288823083795133907611625112950,19797771156020980372297468034073982,229800107670835328323141646994002942630902108868650966822829505275860814873992,1904778086202330969342670066535485443163627886254048980242031297334258256562800015,414716165891719351024856765470501242637259135769123674357914584466,3464762924371913907695009575249846998623153338066347928942087867647379,232516303978301556977295783822736050060190519443370262119321728579312517301732,19797939515866470812043629432554983,127827189958057386138847950746848596319414866893966184216156627049393453591670303084168680,95651886660055429418951190104205023459821715162587865347552069105601303269242602837460762614427658110820603818364382906727068487538348836351]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 137573602670657782971198230878922742954280730278281119585949258401355484144267416906352437539051923440211667644944907223638220178900010574227848336785769799218406585549262334701688265032302240604713046863332646370594373246317640612407659742207775158658125581728652944423104159976493853161425544612182631472667962486905727416428976817200233848201327581500586483806754302390314041291847617783675699664852275655043805936642374899531600710471308190748707679134716500246363513709300456883982773213870671462684475938937646085104248274085655499112867930578782065987916330496314293646421851164446371935929918176629556191360391535000204318889931865493554448786606208036285065355759559801575557025474875015171113283940734564271341048269413886923023502960727852952955028809027415208277505712852371226077207389756159732947075202329744255916529500533070583010807540359049622604203385711119096447114970078006552782756192450477771671024423492814435755097304857570663973588290984681898706365603489075179577642504782336242726351222794240249874793999674195040381734173639015283778044863944587385766750147790418320329999284007892246412234511700185868208202524954365949690613248502280319010853771048905037821689496566277735067649159930133014195572900210739153605096203673707785984533303915503164604364714163534960593484903219846123126941629894890011096790395360416428298956222222038892642912944830221701322958931848603734130892161819124167660644485615261699931285580774410456417376342801078787698438474668547766373610453784175700927944046817062020621506046468781043338120305256091529686995016659659500975569916236031104302079721872983305331524929809576785724685617219570141045183857151816766841488585028988650395988723316414480530903186417197162086210830842415937894055414619691580117658369343352652573058719574263532083316408871406134651114467484640860787888413998413060527655776354447813102535819292736675715433738449949285843771020429001284479497782900248261854417633264008144113339118977767471714128374712152023190762511810192424372886770025433427553516058862110498710879277957407482174519952651633032228606187766579290306201128244336075435398048062930580553389693595508712969678111487439931160033784862862345164987201209047489849851149214150337777727060523557731992428664797407278126774082437803567497712977082431509948575521937271463222665844945792615202248075361564728634468715818895416543117371651820590384193533500352312318359534118382060033177231746268685530645157327883248604987210612773601041059534507725546132477729300274633918027276153078695269555127056367275868828480826827016469176552829882448878673763547196316745185797448747580916721601745870389556177392013695337274024483254151382042004773014991431197650626860059802910004646596115511804187121481642005642868909892610588459824904748821927692751253029915486602101846697765348140573329180519944196600361598363633998075056566068601238731269384556070746344038483815938663713694997453408297853939144565138395774991056398501802526154231484)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [273839142270446966772302314674379310656,8578337496449395683913147050830298566067634344184168761757973504036404482243258402851888672032322,81853548197502012274909791019267972468984192714315,36749175161640532428647,51628990855475472812596443158244539672382406097317433743165380,85080734083975371739830841334800861125,51628990822558802810286496244204990667513983641775904639600582,51628990822558802810286496244204990667511917606439649169819591,51628990822558802810286496244204990675977792544651615950260168,51628990822558802810286496244204990667514573937586263345252297,34683500108955326236618,34683752310534458984395,34093276356190658512844,30256281531265033848781,34093528557769791260622,32322316867520503629775,35420072758239572314064,36750202129710532741073,31879811257309774596050,422944691886566596620520182644684171832851983640702815276637276115,302267762221753456221341652,276876482852898336198150101,301058836402119036642314198,3486190280671449630952771209175,3109856504005696967994166822872,3070233959382329738054484150233,30831778362528642248748757804828634,85080896313541645765783302704748054492,253908023169185268706937721962045556701,232516303317705517686420003973274543522139468798845090646061609191166163470303,83086161735368459522452569527675799520,85079273245348761317871070309357373409,25962752021863399948954746429097954,291380788206617160766244835,153552027870888401300801508,422944691886560608848267316651012995905204570648127312889042094058,232516303317705517686420057863591531931563032753406539731044507538135911942123,183036322580081024427291892988632395578479305400649631749717596478350339504026913927120895]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 350218288909834229688037800311261461313615129221623702172420428631593356598397390734446245195758330360430244959232895423854190091403062406053076938949041182212928522854507539826089597664920533241536303336939480039028327351044047195502543830445315214884016195615954443072183277736295286069831193058052182408606793576952482079879442121163000233375552080195383259239123153949545627953395590182833790188166442359546584285070343500051681151354290059374616179255009938859160913856148757332307622790399951185577947246305827242527672704757632089992152480515221963130087233553199389168458538969084586051492803249436165625778330627786047013335507054361075528665740000970320836201628521978526605870447723967062865009233644974163277751775478635370827044809707453185629012876674991210584341878134442385860991376622360721288613352002267552572668876314950411325758201019371474946351517449733550217501135568736722735514614406091523967099429624111911323140640913796048132892751474313718278038516421950619912166392583874720355512291499793549131747358775611998354165370003837572694328955463740993304442487909369249913773084957366019107283509970498809912731940535592387130080441089565393807775583693903953824105342399547113192454143124943320674683331183685238818626078697064833671739584131277780185405321042558700187220955588304924910853288276238036409792912082542839374365374830719362165733340113076079065006348015199964130619436534096864256691326257891046300721204823916633879055208937350042484315706968546349018732555031343765722574472901167731159746138725461589810339525842931551426614011237889256552573201755506963697223655070956092061953386883721500458795277501082479711868411598513105744639449350004353736366733504782664195937289419299396709350609877795692038618780859059526002486984884180830997680809941303475203964564702621964545971290262840477691314752501789269317000464199738122360084143912639843442924100822811505862789389290852594251700459194967231238156193193072584636876944160509179273183966393083348736457179357049987260501129941416847302245836642775525497365457348941355250583365614828799180514307683582202146412586317304931265853323212242901429708378412942654067388427234516009070026462305625008828222647552094895163070483721056682114218635711519003771162365925259025814844424699728821737183621294864652312554548830465935105687037507839204258034366933205236872437798202155642949529702199380316803330785143294629873990487779751529414732696706531632243110258016415692039298796279235443854877917292172506093686809710471051378674598687492379698723650021590338114873340221020189356224055814238208961820202316599840181197698556703054266729592107102384413960804324243577119129889247956606028710099710418995000189131249235204256238914049825480472746699918471317702708170957316729737560407666743490247685788905749433429566923134076076997801373393790744302097825583202687123710743702783779893088315600176797749674072998217201747132106404726815128029964)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3464762915934704507685005724048180770891116600590069122522306119780360,12282972616882212157563637210131269722503579526812153307546310649484768067913170130900711268042767,84415065212564653396971846764115838995,45097228993795610745175936272583237198339853205765618232465945120072934912776616401565546076599260125941224097912,46773717306586240529583034647882011863333064165537,10304583255039596334212659381979421,422944691886560608848267332986562965380233550124064598068915259707,10142323978210235342823097411914044,2773053392567967126222205536573,13381971624003563297959823989270695592199375169,83085918386032233683047832667863664962,301058541290275639657810244,2466273990020272910554170181990,422944691886560608848267332984568311951514282628331463936928827758,696981372966463275720961035451447728982386,422944691886560608848267332984568798868002517887982104322474166668,691536851607124102752367858209905695312272,1257864355311818869322107767188,3070244839714706269717056506261,2080014540567569833150925644613477519575446,28383337807337099326955569084904108945463746586962259203328426553998494190,28383337887974656703874687352022662781871508302028177985315039150630423028,575682484929238252391027679136993425585108997792796370864768761109724076480170397752544645431035945732606,83086161735366037685794182996857735679]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 166600074464988942352406432035715048646548271481576512073320172424206448447543099262584638469521935945736828033182373090224912065988571840406757737861815359262017598685808316809520496596368772885292592158698742183393748264696778634007164734584719412974210857073821445981959842963135165064331597343872678474543517820111691906898366327452276241019725275970875513490284948029435692264703719936756001089973835678176322385106827510651310901322422155398219873791890194527366821642605440604668944077006062448926240204016514658990748514033866879641593138487440573015148577705222651339080368525506017394368893080308634869504059686870714601799084501249100351870173168937354884119955800879961346909766927565529539469729396463655412611166464775991648369240491457105945207960155751547668217368000785651723203255823122814054026761066365384358520024295026657773786529772483061499297487900011744626686011536185222852255899644850051317046614714361823283972775400307510819383039122924582902758814706493687746642363472612489339132602622377130883900015762804712460975680667139892558214720382281265576784087598500896310389092226893889759113137317400793984871352629047080265595908224322444586898645800635786196429400820462456725676236503432795952700520957040645161337801407970684345109786693728799351047230347297116201981437325134598192307951268481460473757193646537754932606136616397417086613727593210802429561482783257780932206568954920671947949757606048290861972126109276495443673278135625588890827060042374436098876270756350201053575901917899014733692686964258308858452926062229486122015613809172542740161096718860247054720478049677513169246341266260646634396215099487886053897787639313879753542338571732015320837463964826072425657070778162597817598400919947074104884212658136520259216990661209087081370850676466696493995105405841182068069725594686343979609473309127570729966245731250460339756243444213412687626342411972938019787048168631413495126830054241621646315743051711040884355694418088736271083789230117569399665427847862546203868211749357364199876362538104794397301378692239100632133709342904420049362254061289876648447244916802545221524431143529277326300572928793879381633207086585830792461448516873779563579236718740350984966382618951779045377684151571716072967095226787717636903183328206244126439940164830647596263257630162143923092730704177498517614825172520090465790312624050571878042873366399716029379335072196165690628468813585492794805507711729518186284912631534755320610321516420113926117818082427994885317225067273277187528673852336977789632414338036407547443271939612562023798349970140193041894934135396729014799458894972060662532137168819025155476966763877850770749080488749969976755508077471496777530806213109816523570806663979557374928409891413390427999364630740187181728483431755487362206868066062331321097099595941812493344830854741693349513656)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [10385831735697826784416850179443226,25962603507745050016952017342155305,1238076662218841188254977280558,51628990708808668072298258420967811517518833328653738592619055,3464762915934704507685005991809583611506805003291291208467130797181490,14929656102436279525083733486225973,51628990708808668072298254430768547799383055509386317855115832,289508606431097825658254418088611172330050100392902313036568173014436065233468,85080896402656397139494066352808708670,28383337859994450462850071389472686313073573508479211260814420624173615683,422944692401497071703801094773047443509540478024336201903047100997,51628990822558802810286496244204990667510736924746939211106888,28383378341063113482962202037736516420061670509663469969672891505344170573,298638475717465376837388882,28383337807337099326955567988777782941312180951672276589314319145178679894,3464771154908248845006511405556283453270782266583911358075393541065306,1904778086202088329817442426436853959415843960588213748937012036449655592890321504,51628990819557608573552173039659484830938487051992941292604002,1306842482686674560739539740471879649380965,6302367049980142602908198381581911586383143846167433890496,15603904977130648378467555296883849312004254469243857883662373057159190947228042447572,15603904977130648378467555296883849312004254469243857883672276577473546080009575123699,51628990873434404932118578215833344648315723990643553908738838,51628990708808668072298263073996062562583952932267350995946263,3464762922563471071798251639619326820921300356672010019287739780582171,422944692916493401320198516255070336075727577326978787949914540829,232516303317705517686420012964067553253738989619421078007781903377753101355829,3464771154908420424641788889167229610337879322246006180710926347324328,3464771154908420424641788889167218976270217112492714357265148578384836,3464771154908420424641788889167218976270227022065774413901101299321809,232516303317705517686420057862495271741188688262059264990271077102890752199639,15603942082169605297384892183514360836866577318553055967636123311065116904441567300607]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1677494199116307857000340088577791351573708408587000144351504286705121215870746922695862785087332218722438264940597805655487566008957470862941201850306872504225770492482060220727526381042434555173152971535673327794862908924120766731856485038464382728754413499843371699417474214896529600162677764557755554248412402462203443305546211164541318692361042880837092902524500372657625396096716084138011825226774377082010390780240393861719402045201093348075583135387229411269863571221563878021121016592360628740547400227947944263299560204485054650303677128476329823661767277798564099931291011753160183759031086649176844851047400879622223000571788852057958046517413931272145719052307491999534014230338031871184976848310938542847292689402667829886072963743847810027295630509924558086592540047837334005502713072047616428876906390764365103486485186019184540294564066342498202996897812892074239132039515666246975289304163734516770687588194727579422220072912779650585631875935371306892069475458981756345483786268473430639656602107552675145166583628808803196665260863184357372272203049577329651688304612834888040028262529915156587658543430256238940520634256950206376785876496172858924691375560002037702383635052770922683389003576699753095208032468603960021657101335529443643405775078743030042800801984439535850642146554490668689364251484323455038040504808394218804405998023198201356455653654901884852143582277154895444498966206462582238361975069035370323393186321622517780619859683937481849334877189438968385765462283112624703279925432822998108741477248968622077565567780330024477373957962211752454182221834515945046207486928428609310206525433083449581352390756552368987948127501970282912451285614031050193122328682415889119014170072813538409896145535527471907652704540395664377617749285138512951880528440167886365157577815748249003480494253717539825036028166578775948803395074936724173899641176454727177449188193205751013802151703444099278533815337595777770955654911189014173527625301366604020308108244393920396012469480554011394512291055411853815864836658797440275960989852093201816812623617074971416942026125267813651104170370149182370692012887906555628168564893014586370886718629373669712545996867538818923253884069580126727237129977332663253102327304449644114479849135157592353165330708005237066650053175792477458858035647476509774842704257796898423029119344547090167426752368877240965000257553289952980616545336379720734106719648219335237335982985952890929277050667493763477606383598446034175541865521580657837946569089735177268411310271787481845415347908888631125556577629762446307806435009451586137474225199265099638536367886173640738171456890042943400821725772352317005891828773888101771143832586441331166094403457164873709222019571447932574838556795277655339373327580885591043876354582834257305815831367072112233983926392479788479072198071942065285312238759014988975589738353757470604059161463747046469331853060)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [6302367049979785758315256129862468829140102920641778207809,51628990834532885903344545441292765634240989885974886583553091,422944692818410697203182468958216940700790930899200080324370287684,3464762926379948932901125796897474476636243405132725621088570896731208,70273740640530215945941633568276693391140845684800049599357182527430942439178282447436500592935849033,1904773556778643600887152746201641761719269344389713563878379318457894200088120394,3464762926379948932901125886105907765052160708554931478644399889370189,422944693088189776964145619143718558613644388223056481818793397330,51628990708808668072298256427125877252803690073284094169205898,91354825628434349632812491823056163709152664931470,84416120086082913803342902408424967312,422944692818434643543115991928307087722973724092389437998030048416,6302367029883870614294220511835827346273220487402494905800,51628990822559899516333869583189845111063949225869080316005834,6302367029883870614294220511835827346273220487402494905803,295013469470373315278425549,232516414514100995055275924907806698567652260554508113356939740941966572965340,232516304045699780350669821396411510021852270832714118396810990141536360910323,422944691886560608848267316651013158214007470997301054951044075005,167502200899823163720375942702526025214,232516414514100995055447585361568079983107720842221580016312737866813130329599]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 16174971500346954186073592491495062202661144710031321379745260146047284729980859191410676344505447700863884095778595435804481873811795962160698026423348755122654571826296906386926442293071773610772687965147307315919711736012396470164319159009955734289774169834119662554917112630959397473380129249377708585949059053838246938089553400804244614842077458259121839617306315076237087112224706089268260694025207093620656404185385138764512785598857820846369024129859751093007727477608072712487585210716224845984206387814951049908257251424396554565582787028013587614055906382708450077068258568227609920090269516421474765192839074800221038902924227550996367198667918209877211142137529590193308504399509996781115679745681651969029512254113712629987870606672751590691500297563387985396215918594690159324389876599779792129359926214675838442532302045768554216009885868584089347733055712111680006098697043256309874339111660539769631889414699192920658811783238469916595191034781874306792913243717701041735767935393039009393254607805476525701911327310099686323580314928721320142159557339011544838704270142501341357784639497999113726047468266812729409765885451889073183427201651325758589890231437885463161639641043515430029191671214766655702326339237118428926515767697458342788049904079939908330848565018381645239544952240273558777410356974645426827548478315376224012224654755279877109041422901501253742968215395054948879930268045656815978894060974825710089127025053758932664807413576284459495988517962955824715661384972954192541463518451707442083704617855346847610722050578962126264227389502605149703390828435935804046733998118788352052268081173358926642827615125116607072428572243518884657562530824990276550245511696248489262187975605657897759297377810927585291901877248158610454499886666118644252470030271017924705978797742003892057401029633207683351717652754028294773182819166179751248269543496997591705998318658434550452046639899762164408452984271269407906619781415136495066541009453168362532213231518258350828167004291434002668510029640748762819926645640354201367296266713316611323057590870932582458465987791961547381453665661676139237342573444506054627044001693992644562848583812937184907385160814392081662274178539931024036606217022366072030811091267503678050773317433609060651928977464625765625224313917912204761904990880330532680043103881555941413640899109857100323167057006744707186328551080471728570785440164188265330513635385734053311979032788573000170119218500839474716471080449506803403211365242105361331388357651700736393797871770429575999495919052610537051153724878744387910092754327391240502087415360255395332913081084706718038875356386180395799477926802326670009364078459102949340316632128085975025143303244059121493529881692401743631343180161258216710260258543520180632558255918709531200160002577829710377115764113838386632897472498654444207554746068098940103392218174688158529858910236320)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [28383351381115844122979441572456943008253272458253119934853775168958811648,1904774467699542316377809004694077643505961210793979117657114493834309212841102857,51628990831543750125608420218449142060842377492990820669640203,51628990822559898579669901479141894274190310788115670401732231,51628990708808668072298262408895286814250196182418136207642259,3464771154907856466282750242067343104564235708286203582608460328390294,51628990831538268513202970831396809872165479587009455029407384,422944693161614859973281957629086239823760178191472723214296075929,17526121473371511968435389931474587,51628990822562822698014492977271237613015127973095284228935324,301058541308287835116981917,232516303964754111528872903184281407102734562693838631194959661965393483714264,3464762920153064005409766226409838162260290231402898962196445145255665,6302367047422157892986176022976272333505336578005443465119,23042055352555132662802367977934752,28383405301005160171788289983015723715247331420249130336904608855530196901,3464762923367455030389871381927457340952223270101333217556092427358165,11329998273769535584764367175291858516746719208,28383337868221973249456101600782859019593858397733636421477072790438727679]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 76896253570907904713414885828129576417134509304143884254230891561186126309078172009361073822117484215683018804577904807747981513275872767245403999740797827016520956018712175477509451731196495585432159253360200437694568906652667649332511638382149602519925444507750019134884853225528226738656137823570678166674183422097182924305811842070078274022933840929392194499488425471212277004336997095297938067705813770070493013032990564767376108155097348251489548841101715065458449781368172391113735277591691741656074971222796930716807806325263258347178048409580020848309092433221585063568668298038779399099966716828272372786037312232520666701462714380480756552873917425157881691432270645077775109328694139965204373694582203034091298522166668401735036505758896457850306758480501478674888927939413121371311882152679149164869442210277518236049744987397834631985968713070030634323911774687494055853856813190793102843801526926901269159039697195793595256588563990404559620626682187526105921064333663707010010922816330824104112253306856857933609120309354929602080640625007531401228908146235475323229153128943174213832637514231611989011718859700981453384179004060364112156019743359409263654229878845551102327567141518247340886808352507675737137250257078743940513979666308543790380338694307234397700143774240520939027805506605063764011896027299295212146761899000407585553131085883094452530259478817417546301502472061811296450232153148421758386550440926712466402820075531182457191462501336511446573725121554785795840780939894198156720307969585484486293306984566566885494359447819912960013265895694714700063059517920647690865197678527165205579876945014825168431784624514827342671571765839215412932300233561823306643693529248107083417234812307052221409955854086889169946274093149321783405779779941868743075346525821567926569299298027195878248284183924103079053517127412800098347422492211534071455466812466902298397353000188673112514472873113965685210842683969501632720277831849840594464748982140246008217471689729065431101581055980440016719034844155810029419086948395218787041091580075602289167493290812298936373328819494598422924724717072822478796597022708659341664449437102540813501254467774176759157430650126299008674921256797895972079600113938384508561718515077905307755457682691674264495551903612781704707648704549014006685012162648794535796132736254644968830882513048933989732994648940211084084198385485622461063573462240673213531615403600519548408251391815144767617923405966215707492213005306254564108076674019693190475712158622994592899696245911705961883091790958693828535251487649920879632260128846263304840724355570008441793027362938121611281601706213982867116470704437687253487468099785687165575613641926900114892638082523245959131919888774908938187161085621713113574171180638934743416916269119691969977684782094716096215110297529527295798732640529724237197779825518804563148321309548871285656542528248)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [422944692793815929434539401540225885747059148308604045446389616661,1012801296524317653968017120722227262476312,85080734083962072817891212690069278747,51628990708808668072298267060949853435650988433514484084953205,6302382016487302845426589994667251431518928141746164388017,422944692793815930165468642512784282331270238167595024705016221878,422944692793920702296049904080706624988124136150405090761725890744,25151356629110853625134670737821881,91354825628431690690142161770384411806582801584316,84416120086082913803378940003683946686,25475944477188039748974507700703423,224883521871146326923399361,9991888207702882516230979504781473417832059078,3763492480381408793662777610440,33650680702579786305737,28383337879748540895375562798860190417740547034349745032145819631468073167,232516303317705518088179109813830754188959202145700440196128464663745785680081,28383337887976062774663414699309285609031164441323946071325904496172650707,10385851615280202795499763614634203,51628990708808668072298254430768547799382169741380817347465437,232516303749107449488115824854551743039316878009686259479611888028906932850958,67967944304120624215723279227134630221280915018029,1219712916303577200982229143683435043017008,1399382006038367539686694254942366932455743,422944692499603726178898891351771572617314219451917494098590617936,51628990708808668072298269055846562122975626653711403112649075,1047160340136420964822113531535606286041837472943091958893739049219072384223596412772694282657,422944692107257927126621192999009487355299429381591603918922502653,422945697620656790117405870259670041503214634116296900437661897214,8296737532092033153651576005332534172308001279]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 80250578873074262447980191727818835789702609461711093023248999972304426703222141008201594491627363908244081194253204048309757908518978400203265192879007118497772364309878512851110649442775329092006800652955286325180102929016862311435420571694527925407118412873516139202332198517426231293769467022762406901627969966680135327907752168150612531806186800740756629864389869017232787098273863166346287756159701397668351833484022871967148615508068227030189601878497662738651170632249640530122976032854420281716461470917744493659863875377350352544332443228570474219132771621373419761138797280512002157300300966937707293316077220374176033069778812170166129692735273183897657769624702011550630435496058835964883317802975207524441712485139953763837328710209671396038483033917922376103759764949711325893536696705441970946010856456108158566499996091884399166117114962858360123815316546581190793459531734775185548960085836231022155294172881335817905910901942214262122796937739278131405873217201315735613588950940837987628118019329043683757254087966822040064964939205211588280408805869053553088245417601615016362798330272258719816066791786729998830547554637815893474129581128060787859377354738431816608480997808680098407966267419346221717750206024683923810030326448455134720986240407013249559629568548147234079475429004984889621521241715798595927422804593899150101050909276567578492459878825770977960438558256667299038023615909199472464419553743671901881304113599344856883658938595965257591914887773258347317671892066917354830420031250042463816430091247249409625524566455100238977084072351861217602630520093766047930091890254027370409780012531383414698358357381698451091291725574857135782097153131849439122011836276943219489946122593758622918270563998918073372691560261519215217534617031154249365218904247964886163451603906606107464132145985512363757907877505435270318979936438779757871556387444066282752871952837618950625649307905605332168862685953582143913690699855216974955162779373002368333740665298291109915487437031001886954514231594261103780734914213951100790595087092522350511650005049802219568709382827597349252062182065204248804127215450227873776641931800337346725421146747759887819463462182178765022636060238155580163486619819329275710806432003035298574096949966452382436329594325993471519814780694685737610798969446994088285411247245833248681887873762800747858726428361313955983586598893262489951771089711593678174206939834768335125013859654535963733623529964238700035363941026264223725386976720229530556743529414648772884230296612637740968733532297148902238138888782815054885836431195823146243940906181938778210748683905167189106565162446652271803860035107667611967817720786192778538977976454828490973719672343064195243943824042906082568395007651837079300103639492320943198811659735747921795131548016492933649656839029978253799397944814309803877059801383558291804230207123875907441621812324715812213345919770012)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [9991746650238243485061969802780788426531590802,28383337807337099326955567623402357271709444578717508719192975630121358028,51628990708808668072298263073265588776287135947016466680697792,3070196483124643542324197970881,6302385009642656099115766475813787624802718904330379776962,232516635369984091348882702578478078138212171639421473782067405915176817316863]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 36979611829065269960077875161561500374036561477905734572854368193576349493751044591515345780935192023272470198320644174893236275293163520401042222635143952668501871251152482698264121946901833119331366538842593261977634026568377160173412293397072118729216715557388950137326197297157121597445851502123732735107796028335850535395346137518905032863587409205528843480600299988783984127134254402613272826576508098657946119336132282647447976945433254127389840043836274176871101641404606149684495378362889415033260227137966597596976974470742798568287119679246817663514928248353109218615915234129532932598095876374386380694685896910273613133168727797034788816123396665145721560090751191607094141854272562988618581211801411806442896630828147537907212604273998552964258218949755461735007337137127245559706247365249027295489244139301131327220927839840702861488172445502330581244645643130650726983232257444654825822797559020049930360748961246590309974617493652045183667825229282217929267266103090330132070179106147848941158871851284834917709833924916137711666821794324016722705753675407711277563547244911935871227483302901852976077183710872970761120272247447166766389712532530695792650846943857436019558128430886714684672524529271783330843315479149179998898772717895838455904703249740577631837975419250551113422658472107968590792819854258070264139733424783020134914028652183012774592043887985780800714685599932323374793845353450594036957003862734441647227617337944452287802866089109981898547809867136475853170364551527517236474984954384742075431365422382510587321554366161027835801397183061056904552195492587065529328870785057004328689560058537719392476354466611889203752512383810576804418646459473729299826248766228984229793100697269430984762512340800608770922600094615421519089641080973372486406556545935150323320233008715007008200275992275691546241829839242138443220146770120807251110929936128996890057251948813436918787916682794994138894408753351541251494258834486268619541625923920859831321132100318471688535706572526713937658925508731265573152939272657939654848726103969902593565185863099753916342008951306323147441368980510823029064529354562490743331752396760951210913987529040417867414295084686997627033296487147273897374491322939673567805001461372015618252064382833990302376829976637091682014824284835827892576700477520268425133206704730297958256677325214097781811005355576265201448640923471104114794286891453851064628178108751942710505777596875832049911228887042493357210139324588435769171416073850661453975587624415925981490612136523531394675006015996592731207772731980115022357897787116693587376135240852641889522286530533294691650931001156345207117773717846044063981769637918662987185051626187120164253395728464475026737770639424825845002980780419952265091445820674782270150869191530901020221)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [769331912827620924596462593574309181813624841486390657,6302367029883870614294220674134718256743716047777545770370,310731423965038532850406787,51628990831543749144342961717339944907046641546852934393714052,6302379023331949591737413513520712818907470393630683747717,6302367041941526752995290079712454210819275254295696430470,203116214722944002122077575,37487819466748268172680,37486108090093774361993,232516303317705517686420039902465777149324334471641278647541204235307285665162,6302385009642656099115766475843535663183989962568832570764,28383337892908759968771917723869780993410835824479580744851302142964585871,769331912827620924596462464791067656865452487995217296,301058836456188619644523955,422944691886560608848267300296855944047965741736190475148257580513,6302367029883870614294220511568426245041876895433583678949,51628990708808668072298254430768547857411790016799297325946344,769331912827620924596462464791067656865443691902195195,1247007231624068072878970113661220078779802380834945748293693512585891307903115120967529223861747431841513097431541081260986271751463058318906879]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 19214364307942046180786414465962657077525926735088310882555838621111653735520066719642399797548117778884988537501534090275950949235031762051017212904726885806033567634977505813920634533899771790542670678214309233506261445661177546773238292951637940006734486769598134500151351637157538500760419632957562913637371628390522440212077482018315281767958065061782256141018948396955164756841733208609271070450683354041620120592572012768530477417796106067499198459282632219380039561906402810596324314367310601071595684607406221198917754069819387137804263517920609057314367663568378425904003342999412505895580122507932279365460766350570819187342572011993141948104771945465990615240523683543218995989203310116662922970327574385327722493308300495926262563890719329391261572996974862585734130666008819575034039774401681517374121054078784930204633245872254200089416039707077316898834881531673420266375163112644719897474541218492467849402423222747760121076820804032314881155180883550768262821208960706542846319909940726617066329097749201952964613705641823928480613639422864543155603500449496405115633378666280843436475043903829421725540260794943206996612018373801643001225946258086696648827147468809129468966650910467657622092321097010216537602346335371066922890228521962948942246334614385315469669950181621340723564257607930773928416588077138676215823804635648500458508060926802462062571043464174599171310234596100781743915579961768909054910606627942738589968940811895782176209399330917972643817438231171581982004462383070316929096385388961953680793829671972028988329549601221551219430540999858920978255811598398879862919485696354177481386989966356854007582423452165501110381200274341072575619582901975795427176101823940804075296562120421255791157135622745651834895716179917321118970349396334131894182839501530816852560772515075687109647688817579542825739655236085672560899179894314904784299172555346514727687325765482250296150159210973826998845413524561156305951779672680297470331819593781699922830172953325972201392436232449133239112837370043611575916025872102174113312107886003610795925522409679527051977267175383076184403778361257068965882727779002469777558016497912883769356108769958756958512169024446441229006150682977491293148908883352650348507869677513830632584052389607635112565442930023431344570105661058004140977289878467108577907088881677853959009482336470174459972540865798114266679534282405205907247498110266564872777419296593024604437577442260406714295840712635248600735711498859021812530847819469227123965636223635858460303976053088948529418285569285659749918210421511476161236498080899377202330354608520798662711103199385833226085866588933386539197486137372393239523606673434624384855765614664816641676394056829069885345942323661115097993172443121186857247625077247361925589118629176065943557085189084812756687453363441362720828008284511572152865800996)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [93912587015090444897029109471565876082203723486984]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 265 s35 22016 (Replay.Compact.unpack 265 22016 1880215984920255218960606942588799427756671146474284869248378173959777417087871871947812421894848433612968079181484135372825758864654127612028900287505334329906929475409406686156608827102130336427081584056968122595436741993648324024352270503769176836348250238763409349116827576515693660669263303043545434238096550879734092845848787961265082456528900899618912199352843839284471947273370312169074311202332548804989560711342362282751437948028159314136668711282042455969708493739974369989691542626927313135156416892665092090138609808541224073863356137978332317272354735113730340792844571567498308441462894213756987459128437638823968404727821594968095853469419768100300609914355551795715564727494672592125421381410230698069729692224835329649384130652070066702742827416915657913060312730567520130036245747730231255158825884478340041527415950094186714381651207033652367136820874081167826746515812522759548445489388966830755133237630648506489777214686335770563176281606278959794466758615497771136732190221837812213924163360882166905210594366261547091395015269531031250600533822794819663493636560381901532781913265011182130654215131854191475596636705856081571027448880195932201406124734524585357177158886969765271160202925691829476803834294739810075799984672901861835906829066236016489519295369585576036500865940501124981816512257238419796296343832905438855182830045284171779618621962347976654800034809702899249244971371159776162617846640924619194105988324)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804171798923630272994761094826822941560757838265570316584384870182027264 := by
  have h := step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))) 22280
  rw [show get s36 22280 = 232488804171798923630272994761094826822941560757838265570316584384870182027264 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have bit10 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (232488804171798923630272994761094826822941560757838265570316584384870182027264 : Nat).testBit i → i=29 ∨ i=40 ∨ i=65 ∨ i=120 ∨ i=125 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=186 ∨ i=192 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804171798923630272994761094826822941560757838265570316584384870182027264 : Nat) < 2^k := lt_of_lt_of_le (show (232488804171798923630272994761094826822941560757838265570316584384870182027264 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804171798923630272994761094826822941560757838265570316584384870182027264 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=65 ∨ i.val=120 ∨ i.val=125 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=186 ∨ i.val=192 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
