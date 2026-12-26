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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))) (.fork (.fork (leaf 7379454313395251101828) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837)))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 97316511015053) (leaf 88520417992841)) (.fork (leaf 114908697059465) (leaf 97317584773261)))) (.fork (.fork (.fork (leaf 114910844559497) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46731190509587) (leaf 15944596496389))) (.fork (.fork (leaf 46731190542357) (leaf 46731190509573)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 6715326495144419672198) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)))))) (.fork (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929289) (leaf 119307817394327)))) (.fork (.fork (.fork (leaf 119307280490633) (leaf 119307817394313)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 8043492070650799079562) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52228882915351))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 105014166282391)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 122608365592727) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 35736342749213)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 88521357598865) (leaf 123705863954585)))))) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784))) (.fork (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 98417499201667) (leaf 124805778268291)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528357404677))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 99517413499043)))) (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 30239724199971))) (.fork (.fork (leaf 56628540203047) (leaf 96218610196643)) (.fork (leaf 127004935774371) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 127005338427555) (leaf 6715398561535624495238)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 128104447402121) (leaf 101716705222821)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318121808009) (leaf 128104984289445)) (.fork (leaf 128104447385737) (leaf 128104984289417))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 58827026571307))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251)))))) (.fork (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 1417261))) (.fork (.fork (leaf 59926403964941) (leaf 26941055082509)) (.fork (leaf 59926672416781) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 130303739125925) (.fork (leaf 130304812916909) (leaf 130304812884133)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709974640019669132) (leaf 1433647))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 105015240155307) (leaf 97318524510351)))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 105015240155303)) (.fork (leaf 131403519221927) (leaf 131404458762415))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 62126769446929) (leaf 97318524526761)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 8855301943827497320616)))) (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 8855301943827363070096)) (.fork (leaf 63225610002467) (leaf 63225610002451))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 103916265447573)) (.fork (leaf 101716973625493) (leaf 103915996881045))) (.fork (.fork (leaf 134702859460773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 94300641405253634983526424) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 1531963)))) (.fork (.fork (.fork (leaf 105016045559963) (leaf 138001528627387)) (.fork (leaf 103916399583387) (leaf 138001394393259))) (.fork (.fork (leaf 138001394393243) (leaf 105015911211163)) (.fork (leaf 102816351084699) (.fork (leaf 138001260044443) (leaf 7010609527555859234970)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100905971885)) (.fork (leaf 1564735) (.fork (leaf 69823350956091) (leaf 35738356211759)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 96114251522628260181950494)))) (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588483047582) (leaf 35738356228145)) (.fork (leaf 35737953509409) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042021381)) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 44535120453701)))))) (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132458688525) (leaf 114912724082885))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62128917192781) (.fork (leaf 62127843385361) (leaf 62128917192721)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101553901350691461298487368) (leaf 132505178579145)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))) (.fork (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (.fork (leaf 121510599237843) (leaf 119311307530437)) (.fork (leaf 119311307530389) (leaf 117112149942421))) (.fork (.fork (leaf 121510599237829) (leaf 119311307415701)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 52232641372183)) (.fork (leaf 119311441748167) (leaf 122610110881991)))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 48934106603545)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 103972048137830297584173128) (leaf 103972048137830297584074776))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 52233044189259))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 138003542139083) (leaf 121510733373595)))) (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 51133398294557)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 123709890978005) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 8265136760400524181660)))) (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364418591)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726))) (.fork (.fork (leaf 1843297) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 141302345474265) (leaf 141302345474209))) (.fork (.fork (leaf 141302345441441) (leaf 8302034753247350751392)) (.fork (leaf 1859683) (leaf 63229100073059)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 57731139018789)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 128108474425509))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132901) (leaf 128108474179749)))) (.fork (.fork (.fork (leaf 134706081079461) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808136231)) (.fork (leaf 128108608643271) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 62129454227529)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 132506789404901) (leaf 136904835916005)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 8855486620552901755048) (.fork (leaf 1925227) (leaf 59930564976683)))))) (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 132507057823949) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827)))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 131407411994799) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 141303419363565) (leaf 132507192107185)))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (leaf 141303419347177))) (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 141303419314353) (.fork (leaf 8892402629997261095088) (leaf 114)))))) (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 139104933028083)))))) (.fork (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (.fork (leaf 140204444672243) (leaf 136905775538407)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 141303956300009))) (.fork (.fork (leaf 141303956299993) (leaf 141303956299961)) (.fork (leaf 141303956283625) (leaf 141303956185305)))) (.fork (.fork (.fork (leaf 141303956185273) (leaf 141303956054201)) (.fork (leaf 136904835801273) (leaf 9187586568371679461560))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068443) (.fork (leaf 69827243696235) (leaf 69827243696219)))))) (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224653501)) (.fork (leaf 141304224522429) (.fork (leaf 9335178535360133824700) (leaf 2089087)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985967)) (.fork (leaf 141304358985919) (leaf 141304358953199)))) (.fork (.fork (.fork (leaf 141304358953151) (leaf 141304358887647)) (.fork (leaf 141304358887615) (leaf 141304358756543))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023841345)))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926084087873) (leaf 141304359002361)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304224751857) (leaf 141304224751841))) (.fork (.fork (leaf 141304224686305) (leaf 141303956250849)) (.fork (leaf 9482770506746634698944) (.fork (leaf 3162371) (leaf 3187075)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3211535)) (.fork (leaf 3326223) (leaf 3457297))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3244315)))))) (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3473693))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3408159) (leaf 3490079)))) (.fork (.fork (.fork (leaf 3522851) (leaf 3178789)) (.fork (leaf 3195179) (leaf 3309867))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3457325) (leaf 3522861)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3506487) (leaf 3326265)))) (.fork (.fork (.fork (leaf 3309887) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3342663))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3342673) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3211609) (.fork (leaf 3227993) (leaf 3211615)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3293535) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3178857) (leaf 3457387))) (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3408241) (.fork (leaf 3457393) (leaf 3482023)))))) (.fork (.fork (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3449251) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1105931))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12214255623) (leaf 12214919222)))))) (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012)))) (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 100065222246416) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201194520)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 139648178307096)) (.fork (leaf 92369580261406) (leaf 94568603549726)))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (.fork (leaf 131951999451166) (leaf 139648580960286)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 100066832859176) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856)))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 139649252048936)) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 139649654702126)))) (.fork (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 139650191573046) (.fork (leaf 14227767375) (leaf 14228774996)))))) (.fork (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 139653010145376)) (.fork (leaf 131956697071716) (.fork (leaf 139653278580836) (leaf 139654083887216)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 5, 23] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [5, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [23, 5, 53] (by decide)),⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [29, 20, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 27, 23] (by decide))⟩,⟨(m.upC 31 0 [27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 16 5 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 30 4 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),⟨(m.bitC 43 2 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81367350284301,151736094461966,81369497767951,310099059052560,327691245096977,362875617185810,433244361363475,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,59379265671196,332092513292317,340888606314526,464033908625440,340889143185441,464034445496354,393666775060515,464035519238180,85771840229413,94567933251622,94568470122535,367281180872744,376077273894953,499222576205866,376077810765867,393669996810284,499223113076781,499224186818606,19596021807,23354118192,27649085489,55572729907,57720213556,62015180853,53959954486,57720410167,62015377464,62015639609,57718050874,62013018171,178140481753149,230919187501118,459649822396479,477242008440896,442056560644162,477244156055619,512428528144452,459649820430405,512430675628102,477242006474823,512426378563656,398961164933269543421546570,55572861003,58794086476,63089053773,55033827406,58794152015,63089119312,63089512529,63086891090,34536232497912903700564,178141555494997,204529832726614,459650896138327,521224621297752,459650894303321,486039175204954,521223547293787,450852653797468,521227842523229,486039173369950,521223545458783,21745864801,25503961187,29798928485,21206896743,56109797481,59867893867,64162861165,55570829423,32174977212080062009456,208931102888049,208930563919986,477245766996083,490440443531380,543217001664629,477245765030006,490439906529399,472846644777080,490439904563321,543216462696570,208932176760955,208931637792892,490441517404285,552014168559742,486042931925119,490440980271232,490440978436225,481642737930370,34536448719079703908483,244119770468484,244119233466501,244119231500422,512434434576519,525629111111816,512434432610441,525628574109834,508035312357515,543222907768972,525628572143757,543220758188174,239722258862223,244120305373328,525630184984721,552018464051346,521231599505555,525629647851668,525629646016661,516831405510806,31947657367,33021399192,31409672345,31408623770,33021464731,31946543260,31945494685,33020809374,33020285087,33019236512,26576785569,66311590050,67385331875,65774129316,65773605029,65772556454,67385397415,66311000232,66310475945,66309427370,67384742059,67384217772,67383169197,60941766830,60940718255,56645750960,302267762492004626020765873,274909317206194,274909316681907,274909315633332,257312835670197,556419732115638,547622564827319,547622564303032,547622563254457,556418657849530,556418657325243,556418656276668,538822176313533,538822175264958,538817880297663,279307900653760,279307900129473,279307899080898,261711418069187,261707123101892,560817778692293,547623101763782,547623101239495,560817241297096,560817240772809,279309511921866,274910927491275,279308974526668,279308974002381,556420268658894,556420268134607,556420267086032,560818315170001,560818314645714,560818313597139,552017925607636,552013630640341,25962752060549764190518612958613719,25962752060549764190503218990452953,33945864616760112255196,33946116849130403926239,35421892403824187412706,2416744297419774144179768430819,295012731564574974149791973,2525699939344351588941450088685,295005647204103767823323376,251482546378130106297258231,25962752021863695240977312612389112,23909610725211147211003,2416152829,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,3490025739,4026896653,7248122127,11543089425,37853958419,38390829333,41612054807,45907022105,120959970414874,120959969890587,411265941475612,398071264547101,398071264022814,411265404080415,411265403556128,31289353326164871090465,33650536567599693697314,394124871286943072905269539,33945864629959086248228,191337842970917,200133935993126,186939257491751,472847183614248,481643276636457,468448598135082,481643813507371,472846644646188,481642737668397,235322603573550,508035851194671,516831944216880,503637265715505,516832481087794,508035312226611,516831405248820,2525699939344351588937154498869,26714110299565811962167,2476177510334501902959958921529,37635807919851809476923,257527913381994995692802365,2079954478262363281442927644990,2079965361398734984301899256127,110876397889,20203726429766389912307142815322439,295012141304800008190693704,114094936393,29856974723800339790458176694391114,461828554846805744978694476,473913975381508598435877197,2476177510334555939557612818766,494455678061052546466845008,23041778044314926414897535674814802,2367220645020199975997378335059,295012731600610359648588117,2060145022143449308805405741398,2476152119350389026210031047000,2139382855178826834701491671385,2476177510334592010144664064346,2436553755900015486631912182107,116241895772,116243075421,301056917940763964056211807,291385511383846930658562401,36750364204313750999395,461828554846805749273661797,295010370147117758516138343,278084965896596592349352297,19797493857452180284986300823703918,2228553225847193157073919119728,31288614639056880046450,3268312835528038054057002471796,291386101679666085457367414,20203726420095426365493659035701626,126291426936989628764777006963582243197,110874038655,301057360662582140735721857,30550979072081988686212,102284431749,3773395991840173693419877044614,696981374102783336584288512231770890441095,113021522312,2466273990020326973536880857482,110337495435,1862087914042038434918423728525,102285480335,3819501137640591761,301058098658518453699350931,696981373615926277934134157719443315626388,2198811231504886504404969623958,113022505367,102285087128,27747218134252147839386,2466236504464184582819367489948,105505984925,36750364151517326021022,470277161668759962972721567,67797605706495997883648211980384342435,301058836672367999631790500,3070244840157428127491185906085,278084965914610986563867049,83086648552810605844948581005076337067,302266581756288517379789228,102823268781,111948763566,301056475002715806500065712,102286004658,3773395998924588214412358717875,37192671763905632932277,111950074294,3793203041324257920268678074808,3783299521305122734857978089913,3525801946881099906468214346170,284130628156466261864092091,114095002044,2228539926482603772240298643901,284125610047548079492993471,3367459260879326734260856033728,2357267556681259363553881133505,1881880445346907620353327534530,1733320387077744279796490441156,34536232493505190302150,303472555520285030690853319,297430878405763610013012424,1822452069906183584195434549705,1733320387077744297390018793930,696981374102783336584288512231770889916876,301056916553430933890142670,302266581756288516842918351,35421784130496019599825,37487819466751489380819,25962752060549764298607202233389525,25151356598886822673028004585443798,244588337076039802588686110225809773017,30830530399284500837764638853992923,25151356598886822673028006196384220,301058541308314236013515229,20203696709534483516373652621890014,16877015031739133515244394089550303,308312391481982579375968736,301053080261064202217296358,86177976807,301058836456188620449812969,3773395991840173693417729036778,70456386216624323759461067773664432622,23041728506159402222755218484400623,111946928624,86177124849,115170382322,3179184777706134175467579642356,2050233037134693367833318298105,461828554846790351815905787,342131024789609270453867006,33650536567599693861375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 36119514300378290537193486993542067927899443690466510892852352851781072333413827310064945257823937111810114936083621418101554347384126113866241886978023106317184878221273982276064151305115514064978301832236604330612259532498985536781352805307711456567992430089131669881281014166956984101155929557939570139068305973706689816305445074034368552461375189557617395281589584000336539980105055072548081743390824958903150957848746986499872623114526701612829600381764051142676100513357211476927546237938784512266657508474582486881810476774434622004091454419109945067814971838725062946233573892594337209597659220855211141575540713811175334712220057988280838094717090074085636155217439332500648869242823188216130330992092112420257662210283561964460464710544982645795187410408369944286142570369181429191924357347550778458733790646211440065841102134067345025239084301988667353868367067823676330922927917653745020920340146619689995937115189862861153212781089149143297185513185461816816425377289573560253990769848682955784368287753699184337527630344269162424148441535256261793916137700682836851820757122166839280342219351266061443027684663503448255028497947886347175572485256523083709940518270986012077544111796523177984964916626634431186603360010765616838317396578678892252588886365361606408810063696153367568207056235975665787295948192880455343641227608912426740850359148033613338387437417322467184803579308941358481179653313796605888800743941095796337614453731542184070586633211056366719031528353237485048816871107470619779610164556768008756950793623025265654467405928724050454519059922552118845275405774881497543222098519105315958371067929550118587639287700877243701687447342304054143278939619757232573603769804793932511238140777993234069760059274997428176359391006263925867666374380065254278304001410932461030734539562527087838711586575471197450302849024905693243623773576936440440990078237971851266960342688808499644523449533529175599225135122255937720270894569614895659244949429616290838641058026393952453723543970802611347939082828008779134699931013134842334653204450085976768307906671518661630325748450771653475126914719337797871535493241812010032643356853900329149793832684848923547473740129221552554630770854199749071830215724104390373739725701368327462594789678689678711398583717660095648015733342971107697785746999970615267895401562680791593729960453142309159503005811514422687722045123025438985005668381079226401176859294808702047866000454505743700104512682914145726031220577924558703584756516695491080305359293031572798856096169517353925914715957325749599146769259480781018394342454567062427184345406219825821415234313265638145576721878380614265001970600314532085232275789551097733249219909472360089195833388939479805729663092029950174945779847427304377916947074641856974409338733888713055256034089729551272738860199563793111873209181908097008459051637734317099362735770666727857174749676444993725409442266074139369896697464123192088809077140158930333679927600578694998602638224183973719333929628236539597157346930255679093607909381986629231688407979039833901730370962108476370838020849836371100391147539949181222302785540610240719284473046946126878534686408414176734680466503681965826731468424050612891368899556505597069602947448614199163170528803411118548573576122481717914965008851254455239251627365597648741173977929560998657458557104137341141673370357819366638950297515908058320144048144435924595388659043027741176494432145476253453547345596505189899273451522435450751308899277818936426677475237955506181241716396379776721147177117904574095227463876386711446284226760667214671275923619547113963487876132409382421168813471707354167561504336867956760118662451615390114865028617918854963602096470235017969298004835708456513241644272015843997084648452143141196121897400049346868311871043651075633143902947604538134202784103853696397966873056182586935898714712741111715931521594710944067392568624771037640182047895287289784480338999392511487996392785095014632477548701453793576253606584030273587145605513071138850895141208546842518160924255911521094577493592864788799430837706025759425206606639662509111769307750748541170525803482426029663480914145766748160670632674299552016700241112661969229295218822402848368002123984017959317799687625341179545161820215961410704191865314442328431396117392847473076951341596674)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30830520495764186554687255288386049,250273620774712451441103369,3773371812585659403319759999500,4288379048182891887777912721933,479958604479581744309408272,400169500385016218778800657,70457359891139638563532955323616924180,110873776661,115168023065,29856974723800339231959038557590043,696982703574227489305465605738508566008354,30830530399284500837764636974944804,301058836672297609680687653,2416735828444972180940004954662,114097164839,115168154152,2545513032866859723422497837610,195868859424670205243167275,168164137183839846872952371244856054324,227305210955793596409877045,27585315141253940271372237661835831,276871759909884336914338361,28558900489821458297999871284515390,28558900523671824005096054492926527,3763492480676610742045980365376,3783299521305122776637540635205,3783299521305122741453168022086,102283252295,3773352469772257303686535320136,3773352469772257303688145932873,115169989194,3367345621852282965716307153489,295011403236850093464883794,102821302880,3793203032468739777818262508129,36749283285420354081386,51629064439212158100089095688150514272741942677370486429487859,3783299521305122770042350047988,301058541308290038167606005,3763492480381408725488492253942,2466271570988042082564615312119,31289353326164871647992,32027223089113253712633,25962752021863695313034906650448643,22717170333585490824875045145940740,25962752096817538850997489246409581,51629064439212158100067314293516336252415157692116716235953092,111947453381,3179160593728676871368181158855,252573522529357672769500094099646976969,345602356615765105474120425751842625164298479534953855005022959649749661094874,3464767863898324985083915785768845886238435956037906080446339326317544,258610386031142693952013586869029317557978291838750722931128995442172848118138413225796396129786107871105332016157268431757808639]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 49780878310965589896879961531613228033045299572022572259827421043689173488620337459606851196332450496142628253729630937000528235673267412221793723692654456838069189102845306234784857769565334756706829725697995997036760267818162895967370213632505180176698685320557222395036600250915790352615626888882735908456038350123528057772407829570523088506047757928343723001317838632724679079000830041352281467197804216959545760197941856341530479953951612225375680895713911842738776702557579809465042943921846237431843411393876473741049400741657237416902286227880580746178215418548465365832418562325051402569835235686308215414956280322285383258017442836501139743895764509072163158215681165882399046920580183632008114631205218274417872390071946303148022718652836511342578472255715647615619855439270202184438816146051171907262412241361758786045557907762400101072069691309149558778567592644657233824062386967281628265555292297030073606985882607181063358670670883262878968927395582758461313629863105540845477286845917916817982418110858484129929824461411414403367477490200374074133268129738465318898397267002526677575186985074968533292904381364911642963624535950309321409527163277073802849276316062773129223264997826281701974080983415507085810773470465499927255602407705800348008648800414631790999271044969998379549774008209932509362848329258926802051814774325292232071057433493911837854078356114791133297170679300500936177100810308798620244614739502122791641917281624750458546495140348604712050544096073530203408255255163385486537554463216497721349592882413073957641180818081687840990903208177124368994272620601033631163414564257752071855684296740110943344520465563624651968293071624549922024294285438596980927489060869694277225625174293558284051424808086800473772110388878852185052990923802398597923884100338818166903240789510020313203386395256533422910588705587477283128100199602002409695576399870328969030612069450886868583619995493711614691938198409095380987929287334548670271003137450487663447848913905908838948209598098903386285058241191034934841426272559902910760456165882283797359985988466254229886710322363845800449324059022163055762331805407077811042827839475749059940405774522800476374001532438610860235166304527573767402240225193175842037791681215171416688149559663655293738110076065762091388236575455596955492731745253771563732282493036578006842737534015892966331390299361455734111998971878779541577581421790059744788062860117138207378250642077044806907409780421656584180659538861000261385276445803277439192792844001637926009770153840771114097697813450117099645932482757533273411688828426154171253889482769689475660213858495923595198940297508604134044258051069353421318763787253315742705071501800240619384716015172000959962228988111743808475490060880149521261766877215227576674209184457614861522246279033520583695920932812146147607703396418975775325545242846872643230296086473677663487146629758194298317958764139215027583503168289603963777271259371562418759966805187524129850151094396300431892282634998217540424427748734027098111751621110)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [162184964378319173067663356096038966333,5575850602598093892719091464805437723013583939,3763492480381408776077034001476,374776154674522877107835974,127895220370994013727906730510039206600894300591177,257527470516024240295744587,2476177510334501825987165656141,114094019662,113020539983,3793203032468739777818263032922,302259497341767517918794843,241814238730091270764696668,305892030166741407243736158,461828554846790343225611359,2416716485041508486718147040385,37339633152170875229316,116241765530,295005647150034184015811772,93912587096762201047699821271462557776155037832416,4209126706414113260084252513505,23041728506159402222755220095014114,3080149569840360739476367480035,25962752021863695313052503131985124,34831632655246777521383,232516304018752999729116286999043977724705440217971928962599690713047396947179,696981373615926283982748220930853237167341,111949288686,696981374102783355927101626065837685216496,374784271350003903954097394,301057360662648111433389299,30830530401702795198825277953578228,3466348180898822679940456748278,3783299521305122770042350179575,32470161148251430589689,99063207162,696973397761173752458366480077895551161596,29856974723800339718409370964759806,33649959941898096776450,26043881735241000870702729293337866,85080896283817780883480220993607144715,696981374102783361978372380764608531010831,85080734054267234404707669726008055065,6130718568842716715837144479154074700568412177562327127328,696982703574108634964908840651877814015266,769331914923896417110299722848268193645482095953220971,166172891318783489594643439000368780655,23909826915584906827121,302267467254038449236809075,295011108088938300936131956,33649779844097590302070,35420667275173707650424,26861378024972473800058,20284846164662158320711406885868925,1725642296463471030170213359362204005234672552574094945684502188594581,16876708012936655658138089841759638,23909718829193849738648,11285538356791257764309948971861605870817875357,37487062721259958670751,20284846158615905638880020959696290,220050178208687569570338211,33059484033738884519333,288967363785980987213878695,257528946796050265823352240,23041728536384761322409794609124785,23909772878986988361143,32321614270791040505273,3763491271455481050852513191355,2297877871589778082503177016764,1137491850474361174499870091933851036513283189630735811,24339961183164980600127593654916548,696970071039894946381681397786508253992389,302259497323733320948094406,11330020051841018554609132407563051934543680978,696982703574187872805471228394173193688531,422945496753377312500839999491394441415569025651944371438605997555,85080896432386306946043137391003604472,92813472323873539865902374494996795586638238422526,92815524101332797057752538931082890242706958685695]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4979509039214571692813060613732561322305075944427178214152765076329034852148594649309724865965884944641798140122307199920809256928851025299853155154720638970278938372801851318186154671572645335804731092058570912018024377881325807616217947130855781737671380723801518266233264677879705121472670344805771255057386175697153548247500282103518207833685757926720728892043522964183904401296608201580665857010360544670827676575289736296798249058011217610818649463061655956915141284859074107994545455836590314426115685705391014659148449105292696508897354249250852060487837985034542416124442621043730662304483095899555061123506437628757362336807951403681230132186804497949005287128269224572271188671938581169356344357444508964844229292583791404838162486505298032615038375828525368345420373206294445685472323347546351926465325157916667952762632403340108440708806220284437461575452510676959266050139738320145934996436247994606623192733397241128726604443327565708291304384793024505894979670567461794954018229109149150849745155041717835968927820028565645700520740067253660773221805193892599122170197514290549468468485600122780198348723415055424622882104274104630205031572464711752958904643970588515745494880729787807155189804765449126251411130941523899047156471037837492575751958568201296175384022774580101751691123360324798399612101034552832094422701434257239233836907266718238197728072123500656549820869648996516117894239314200232225787240724132703677716422287466758446445451104411817674300699067179204170960269869767848885495470820153994709997863535861410470129753493669540020925484356023158794308544127609430433924321040953487286201867143958790950531782233346698935181948457812162091611801114695552520709410996909018629879201387699773966464400143710919010426524597684976919601719245100078596482685621949298640430016851470329308014115436070845571356578001506316922184615659485950494612504370846814957459956109988067249150918026052367991002767746656305168620298567776021564767324568820578370898501949373012081128501071289486128204636314789774479895727229661846824076489749802121484415796775221744689911041833485368135207456480314238411681788646186791012441382113214510076061354221960871491054856344843335546100324446631262902877499249348565896038817900347591270500329667193345339367751953892391936816835189821901364509109066437279712202170130106917217588686224306265090140736777549328824491168650447368245481937859631164891650910396051845183053066697263215080123479873524276812195458310905540455960474995785835348847922858202394996381058174321559708053029288143842769108850166625347854904833044067581762212711363364930216831495736407631280350443536345082775839028003702997472726088525588351415995595070933297126040836189682503758113733539053836468026909401649482105343095922007248049461140933836924700298893657379394494242389606665794665409306595840254405219189799435556758307287019355105306911122645944167552339265277359915121970554150563729694135889471716711307053443159761942328490033391436153919588858285642521477483876929364460929727334519197929981178989140099187205805456772538356125756665335761219283773675426643987543261771750135989783944069984420905184)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [34240472037204135482890,3793203037191682791817545258510,270826244341085788651361807,307094019379952799304160787,3773395996563116707419159270932,3763492480676610709047746139686,301058836672403184003356202,5709682307679097937632533517984296202503460395,37486702611429177890530,459410703171527897864083251,51628990849489162150690555201532216307169285611237954431129457,295012731564574974148908915,25962752021863695313052498836494196,85080896402675740690495679971961870198,4129922732009881286858633025400,680637185043761743939122031412482794526585,3773395998924588214418801170300,2228553225847085059686940284797,2416724951802412891149093476222,5709671416650001142840272022768066078206072703,374785156793719442012575617,51628990822559898579675345997012629289607053037479878328227714,28558900523671824005096054224492419,422945697620584963889937320550589678459035574936153224662660061061,422945697620635855204718465956773967023349699592720847044971763590,422945697620635855204718259061771403445197568350271187330756679559,422945697620635855204539853100183158460065282604090000438708836232,422945697620632860222309552747378029558921838761111970518945142665,422944693063675840468699343417468344422650739943142422678984365962,6302367049980142602908862995579804045647851394997209175947,51629137999012735035944973612350559600177543227015307167963020,51628990822558802810286496908818988559970001632295768986392461,422944693063630934002855709570820737575889302724470097248848353166,422944692671309085674659563480943154372285325111786461543697127311,422944693088177808362843372506161382282674321403838174098701064080,51628990831543750125608420883063139953301642200539650444924817,422945697620587958872346146647699684163236131956976432722819848082,422944692671267176383833860308753347159899349603895503393427199891,3464762926983629708073564804451729479750760374891317916229460072241044,422944692818410696837807065070009081884885139462378689618313648021,422944693088177802881230972500627586687608601983474008111212042136,51628990822559899516333870247803843003523213933417910091290522,3763492480381408751883483223964,30108185147923100735389,32173968282603196323742,33945288098829181196191,26861594246142497986464,34535439789602838222753,31584104822205959608226,31584104809011551475619,29517529023204852635556,29517817253581004347301,30107896891158669957030,30108185147923906336679,31584104822205691008936,26861305980577678694313,33945288085635041662890,31436639013189729228715,285340291935891636538873773,340930363831959589640279982,360275538129070279925766063,442483380261475680100226992,423142632894712303955417009,423138205676134613663029170,422944693235285401817567878813597247107449862069889976531497686964,308303831273901293110204341,272040779628476411782600630,253902021312832249476519863,406215605402765844656953272,3763492480381408787059264886713,3763491271455481050856539723706,2476177509596668168808595822523,10385831787687244639828752843970498,493256788495342665231177667,493257378863210619048630212,4209143638755366494641562392518,115168221127,113023031240,4288342778194333823703454947274,105504937931,475123491568991181428037581,106580187086,484794307758040261008234448,108727867345,489630601404366731524511699,109799380948,109798987733,109799905238,109800363991,51628990834532885903344546105906763526703353646528099563509720,51628990834532885903344546105906763526702173054907382152206297,51628990834532885903344546105906763526700107019571126682425306,51628990834532885903344546105906763535165981957783093462865883,51628990834532885903344546105906763526701287611191844093728732,51628990834532885903344546105906763526701582759097023446554589,51628990834532885903344546105906763544837388514700126860515294,51628990834532885903344546105906763526698925347062309446391775,422944692916493401320198521699588206989018447655272579035963496416,422944692916523337989522034360190471986188672436570911111138678753,422944692916493404243737041472071283215287393885615597752608004066,422945697620617888598377096227560358608113870715709259332226815971,422944692916493401320198521699588206810740574888342430703300384740,422944693063660868844766886897650673471842771749931571721966360549,422944692916493401320198521699588206969211407026706490239530997734,422944692916493401320198521699588206810750246294899347736698296295,30255578934535570724840,34682797512225863112681,4863988760683452396,6302367029883915215784619033475060482611424443478834059247,6302367029883915215784617735381024301166115850906269292530,6302367029883915215784619033455238934873022983530351597557,32470161148247404025847,3464764572890044157948748885017048994192853330730376793755728823097339,423138205676125801732085756,2416677798529620899475105159166,295012731564541987458783231]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 297818988082191612288650819371886229292148489557455025552418075910373781830408746972475406050529322191753011096935563247472231064485038432363430473495661338114208505406280453846407276057856891716059770055925344902581990515604632644965238961233579954196577402428207198431181388700934877913923053031981912177675016638862593411851726916615951238129917354062095039285807781708614021152470191165328520395049184753714772407264165826448376887803238090187972903652404307430061328544393115845206239412832881536450549151378750283955751621064014266069283897539067386941942705559233797787145403636646674340529943856260344095446749052944714589919157343144778385820620421084863251079334249508575157339246904316983004431244885670492552372171950188334965993923934067094930256233715320668114384013206459240291112301748008211523366369438057759908958294485558095270486729145464533717536617757588422368201904726249367254154927470898377213728024097650341740678662060676293231040652833886203276360893588374571409246281780116275608372663127004120901859032254049054191061997980098536273374069508524599492868416837079190578211950027336645649880805135170023240287724275055899983670929470913561584345714089520673975422970537692053904415444975087761256296792282653974677041108453092430620419321537879741420836165818193223849871237666239006084160308290335032508196889790111519189072183542763169565917493800261446210651970633089890928430361832823085300543110041743125463691599852221005801234921355301863427546758128173700068206675223995354778958279824304162653967198960643313621557404113936580652844187102029986068533886480250877780949667512039722140953654136081855427448126558569458095075610657349784462809512036258248794516744110740639877473132580094356135816201267372045516706106819224080652569388179131568514676625952917315395177893385811304069390683370762446565290513094680296998403621380620584387280727660664734268913047296488720658267536101951101330193360309785367348442709233772459802112043634418588447385232004392828229382492981639136962129286597783442535962535923584731262925378590860680955254514417978910754285138094893489650959598995768463315391743469272435620531153845907979073580365347800427335722977990440613227042310375123833975734050236341495362291095511765021035301378220590679698646323652489435164771330720139284079829629993904368189615631129198098636181285560565799546255053521638386294238491429296144892851287518899847203374859251035130605261210313915894723358821641295313012724701625632130094935965826496032454565332962524392987902142395503158092577384470585815091897618639661355303790646143866423556097904263455924882612183693004213509439075370234110868132399906602509986095552189764069746979792079673786527043991920373315863972845929702522322896391553129605857176881801062516720862389749821108285019826426991361272307510962515562898585439823416421415207720944497949958395813893814146258856075565436179755077462851147249227413506425237315994202297948337113595419641550679495396318123217652361204472313481795130564398476211718223367022695081995672661540380029529280894731028140991442286171895773225568077316055915743670340801061314181221226762361179946871874024821045270483273959495426430857096351394753095293554477707077978360560892238610256539745127774934836166004500)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [35420883269812655396865,272040779628483008852367362,897986070980790432665326748704344868022670013302511623,422944691886563602003620652011947737340633311847978357209217013771,24795342688717003560977,166173459780896683451945461498086234130,170825595388028443832807280296320997399,291385954105665107338074137,51628990822558802810286496908818988573271432275013662789244957,295012731618624756815861790,2416750342639167902335458449439,285340734711818994744170528,422944692376977142684393041398151995907416285574293572061299120162,2060145022143449308805405612067,2436534410725430145565474789412,3819512132756707366,2525695107773648276458404780071,2416739461273719756116578146344,2476144861072528324441068771370,34240472021809630517292,162184964378319165392880931968048699440,51628990834527770112368777268453083177703334975662264247294001,20447046011897116604632826269276211,34240327906621554661429,5709671416650001251793502589716905819424725046,220051213280179667255105591,1742414542274605278140960888175974121740347,232516303883894018787434974108203700573422718817959403244641500033508788672572,504140958497269177328212029,28383337892914385330932400505191942346236641417820178673183640856382314561,422944693088189780984434793224455551853956220858977766055934335043,37192960029468036307013,91719442670850925093404584944758101494685838350407,167502525477800362327216208234809530442,28383337876455522838431673386308524621494869624408159784991668740970944588,302267467019820483630143568,754364311325455059119579091290670544502695540657494099,302267467019816075650635861,2416739461273719753907621894232,5709671412662073875523515135925491547635226713,27156778182317086840923,2525624985795799388758018594913,162184639830051325739460439622682810469,28383337876451906590263058362817883547303472399392608006424835503460096105,2129510768264001333967905724522,422944691886563602003620641122911995870602481019990914994587736171,1904778990827920304317103975785369384125438318076307785510677484187407528087165046,210375525889509088450844791,308312391481982578569746555,51628990708809033447707602446433499860348780828485183461038205,1388492970459206327470186250015796738791552,8578337506397317695423313869826507693841384671811613820721009071257309182904751160913301485820036,3070273862641348312204681222277,26714110365535969745031,2337456890013122228009368131721,264782796933714012697237643,166172485977601756558102564550025910414,2812787166336308824630218070159,308303831273901288814614672,34978161647371867461778,2416739461273719729718365952147,295012731564508993519982748,696981374102476294813105850433238800832671,85080896432356078487782381040131938466,220045750990096677353298086,411048357058066173695498471,290175256011325970941253865,232516304018739833683519169627296115659541809729492639217966702106559476832496,166173297343346817027320409715485776129,160190797717480926928280161294508759301,15603905024176264950035099062078522351743721626772979946247227232056328646001330919840,422944693235285394144461248151117003646139557491402660341397494187,422944693014606036259773252547514707168417730423064159449099704749,10973229918036965091744268722842371766256671161,696981374102783355927101626065837685742010,308312391481967185406958034,166172485670591416561234960056685763029,70273740860555965234135327047571657412841527952228857849912566773004563959327645281658043352677784063]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 147123223557973875172938993085201196497068026443143245287711530533031767809946824606974977268220238159808825301154687668194805558549419820270291981946709261577043293774257805048369974870081147190754063395273994130411272710296134033093513808761815397019675274133601778659029063530240628483005295352004072287678543405991144825935956158935651159144911996442210486466134289373132657856772790609037805854833916252128317999460482208625387915348095496829840272982206754462589372747214089401588096335618593145551237281166192346932520393922629988540331134940256353318988876387074618148891652876834794185957157261089254680944648556851882382299151067679943325539222624600597580329591288846421430047727482327641486301620003718020620610577775930807628284991806763785120248382822621735058815477734142523736197653075519802872317713409199549389805294463227343345816110529210320975968892142927110231169482215669687022485723731440417670642752615048179852533644739396944880513362802798318266609276491763037902870431593298444557396371904817583984842451705770443535891994899199194662597189214686426430749486263145020981599794596381992087088009224632437118083845601249036793880439206409622983235528716052707269815178766199293595369108655665817335001168371135046150042539688687079450208762149940709584386954885966926198486251467594395345141611202767562205104612453446499462077107364460802364429413674808081438998769188062282905598889984604573780779074791918075564527704853776106155035792630446928644891379530569654740276990681744140495259837736422402413428562890253230853680942743165792735069493834347595004083288594141323762804034909994281817637010298270941679645072104567097292459288743209719310516666718949317072091055229734610486703431493446298943120015340573973024644210283091291290479449043625705190472044953300701124533957361368622404971301792229034085219850280498858749032118608784266106540988342148732335629709997290298714879121490007076049189555219086527214055115016067495779729514237980679479787427125127395840409686586630467443258498622206900450038876508230366643236488494210815823253306509579285242061143086810582799337743325405767344012079067652511086456998758920173510522299116374854674689949300096959149685084293959825283851670757632351323221797306670316905026521331692715601101179448500521649151459259921203229489189255980201398325111335662351105316188204454479215941610188922284816541631103787926628312882902788856825200963834645308176139096090029864880975674375885980518383585758832798051488129924445745035977375804191573668513793049983439998474645216212477993389899434313672913780170452051908728150803655734362703903735196268137370326827127562417173811635138557999547108459411398788575642747972187722212260940076325155370936232081535858523593176664852855943102829355754999905266724009764656136625412245051823893429892145249057404613224878386873295490480783248204295117206811349824003912712368875368224317117587289951504466768112103037722776913885463939465856962654680195105314792715040935388337154983108748235981013862442899079554667475936511116321887308254188747937946535531210988291690678293912099959914668563091424894)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [218840368692951995351571177,2228558066273847025726294825718,257527913490109977001728760,10385851615277841612275916682861305,2545509405499051036976123714299,297428516934256593191148285,422944693014606036259773252547514301470704424465899023348068686651,2971262836539134610507591457596,229723652998950395410488126,295009337021220287104064320,5575763486325127390218285850177230595831307073,2416730996431510964296309414723,203120789155166516396071748,51628990843518198727880273997064204690457482921417064041061190,32616654085183168977735,422944692892006401028984183874053242626219414689778379072318905163,295011108088942715088804685,422944692671309085673678303466295301932096586330861162868100733774,166172485690398457189837095243128576847,37045314008291889781585,295012731672674566862412627,2416724951802412882353000192852,3773447981996061028642223954774,297428516934256610371115863,2297893588806168727225953852248,28383337850123833673123761688338327621737262587536933204950970545413725017,422944691886563602003620586675739446615905054784983202590131919708,36455018197933184129886,34831632655242214120288,51628990786637284460309750444754897053715236384423881063963489,35126023839124121131876,32764840562511371803494,297428959638095568348846954,2357267556533577324573147831147,25962752021863400093072131648691052,20447154954256206821151155791469423,914746799889189085788320324952080806714224,23041728512206245164304390127393651,3783299521305176813237878627188,28042438110221288938358,3549179592655149944,227305653569584767202827130,2476166622032429292946103638908,290166990302589735440489341,25680714168521618856831,35420847241015636499329,35420883505112438840195,28383351381115241717345325052220782619048006762400322977297473811596090247,290167582453918325531745160,25385314167316786224010,168822178809387606603971444087015480204,3464762920354127438332129885813079919169307271582429148635868632619917,232516303910900047216176250698381396364907468807013964051397130205999907380110,33208084954392925543312,2476146074573644942872926821265,3763492480381156550297638574994,37192905966481298561940,3783299521305176784648696470421,3464762924974908103909033125658557633959893215904934150906581040929686,2416720116099134423836301368215,2297859734160186512993977932696,2436561009897618968197820128154,28383351381113835180636049837553918812808975939884930928760291950855101339,290175255524937218701302684,35421856282648058960799,2287990063768852693607158782881,29856964820279730287453196325002147,301058541308287839143500709,307098446706524521676905384,307090477604956506113711018,25962752021863400093087530717977515,2515686400138556622119386913710,34093618750726335110064,207960034568794951560469425,3892234614885201898028365323187,4143813095423581108,20284687688992545070144558971296693,273244834714925284021345206,23041728512206245164304391738006455,301057360770741099560049592,2080011867345974132072969990744461946952634,85080734004727866412416634278225386428,696981372966780223431342817348940668378046,37634727000958949563328,270824768565526694137338817,270822702530190434909461442,3464762926983458011689516063240988647655162469125033106150124019424200,20040902584573217726409714872490957,422944692818434643542134731914323849260869195759655752073030310862,51628990855490454453275265197830515937357939477602105161587664,261155133526676654541413330,222466703393909317098970068,422944692891970475126263099608729171158708741046264983134762081237,20365421138231644363140675460996055,422945697620635855204718259061771403445189105869533884926533737432,74445774203715787254945616538280205273,422944693014606036259773252547514707118896497499307502293094407130,23909772878988867476443,493260478438632557954407389,34241282748907394603999,696982703330798934589699265315005591985120,374785156793719442013101026,3763492480676610709049088318435,3763492480381408725489834433508,6302373037021778334914255661959853554680440270544654212070,1383073708244919693518825412260563230989289,2822654423304230979103673424874,422944693063675840468833147888659528161499954252778312848020249579,33059303711606328695789,25962752096817538851015077942565871,301058836456188616423283696,295010812923025336249752561,2337456890013122232409830595571,577178715886279451109385750502753301634037,3773352469772257303688146197494,19797493857452180447155474391047162,1633473012097155418050391376332923274697727]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6835506108111734854718389569667839424875715563112792014924887104944648503044301568399911554496710712607447962716338161976847483273972994423695865388133066409491345502286236171151031100048210164759562280784372017224411972219901102430796728920792046054860346509073285298852776444578884975069802626296674884706979309894103712425233791604328946699530300401930641549112687159231909682149837432899220038968172533064672733093628394541370642245257097612550087391691245671978572314564318592168671764906316227123913757032569638393513926538880073204977085911196449684876364340423710490547575613282444394603707934499932875127632515761408397686036600440407862488115479884590498805092132326565629872447218785516639613205869615331408172801680907682356340724880383210102969453735877666290146918641850924887181310762567921925865433710978343584016632141169079502075303442697842395908562458802336984176080457317503857641985892835100034499259659933415063031153235135064634791969322810570019463278215764020658619897756829854908226060661404975564904062794539964381340743112249330512570827679291915404212797662617540159506955062387969631192346019066535787170071170770083577869190536755708486511365921214735396467713783700945738293948929584375563464477952971727316394241157030920952767186238998800182914178963443258823870589822696581432242476939816827951383228539447578992663403101676457485694209871101122151198616067222751130470143374757428529432712499826455005553631048180238795459278824875748558538273526222728785685273389505512877655704631842920061518368570990721859671430278028922525153911570372464956478688114113744486750120166615975791791516590986423648596519235971864270959496729934131540057942231070055854526321575855759103665842437922010518498040072178943732356124826492311233034705348432291341293382299956191543966535753039988905500951015876420790249698678002756786149987628849386237895797261817778254278549732160757988304322002434123461193399584579817188473902597520470622928433804043717985310508894643332990319845160173271256206999512808490643024113672260676293919699636932712586612237519806504710147056696382197727036237562924247241287306600363836737549402750202423976271764829618717726460964770685724534326625454065284849545341541722846549662838903910922773109565984686306523748825413022855485741121179912457138255062770245689654776308365952012610596631556836622696112259962828171495866150629827722582642061991196075431455347125455691389981979144952907250293261755987954648426396989747511088581632990094281053626568870867303476795021658007582909292044366716188731483184531003518280293814480116778161879341187310720528849798992772372693191645823850419882645767357028527108403008715147737460332916454230639529268437584294248662139038069716477863064716505154732465183393972546280233051268243605988576451545547819717560885472359371047709233753314858457435011365439814125561844354421255014240602501396382132680921193013727310439824007167289366180929659992314878267015620837729927768803711237082457396864079934132017761104612397234986755189284979178494969941165303711685687663096687285946783012683210724349916287984102294748898850441513357074929328553899804829424027012735103180533917974715153431712891661112411616764442155183382010168127072259490243919669050180743347178024)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3763491271455481086042254515246,301056326780088714058275896,2228539924121150308230227041413,6302367029883915215784618790066336988056402036366846631208,696981374102783336583550101968689448754473,2466267935355065087440246283563,422945697620587958872167620903394807360176600779918072734397930797,25962752060549764298615998326021423,3070233959825051595825124318512,422944691886563602003620586673745523403457583540398416417969315122,3763492480381156539303864474931,2060145022143431281212756729140,295005647150023188899536182,2387032521352242679496432885048,2416735833167915194939288624441,2297896000754165316753297775930,422944692671309084213024121678849052429751278085867551718728703291,28383337896205996949264681308435774594050461789482861389361871808015277373,28383337896205996949264681308435763704349132765898597344742180993230609726,232516304045709653980934328182005527514064854222074849703331489329048051424575,11151712112846314364934975364545932863846325570,210376410468491712317529411,232516303749100867469911059959037780243835242117344020056173740326150365683013,262368634679266714182950214,2386991415808016118497273060680,2476167837747515523384649162057,19554233678300153756698561294376266,301058097577487400984386892,25962742157029450015565003040398669,2436557382677474330519436205392,95841983825,24339961183164980600127596876307794,2476149696628070683185024572756,23041728536384761556596974963694933,2476169039441184532649277726039,1904773562742534371835039269042232521172648401477029884900504760900500181528517978,2228552017806835285576793922908,25962742176372263129407868882034014,388084079850313365321620832,2476144861367676229619079421281,272040631477986096472169829,37487819466748268158311,212694653870081251430629978591428779368,37488107906035924114795,1904774467699542336124667553991315253674426684290952687655712519097423135901654381,25680714304861597834607,16876717924921074352268967944658288,51628990831538268513208415349267544887582221836373662955904370,422944692401553943117059142798999235591385384602522931936921296246,3464762924773918137975314915983749958038357682808799784283037607304570,91545705851,302267762492004611255803260,285334093019179959473773949,305893063778893483495562623,26714002272539253153153,17363565088512509717354553282829699,13827159004460654736820486876101890863656541573,16950254236503935526301952709224730419492756870,213351479155266679680882796648219745676,422944693088177802516703018711358525729085776229070205305935011213,3070166259093691409269766528398,295005647204103770776640911,3464762921157400286064790501790132719729515305886510742217905849408913,270826097397764715659140499,36749301299813494136213,257528356446190115056557462,3367337155682124784364033809816,3070196483124643542324197760410,127827493559367302945026856880516632796646650206128640223857177127784483911367795212721566,718423425268524933345279562012261670801900391610883516,168826884992028897318206788302046928321,127827189972881491193189465247098425124216917748308786070416149180351089339949431009484231,34978125583382422363592,30831134517650892013762891859533282,3464771154907537707212077237244379322445726992802247218664041341689334,27585225986602111447124848237223415,307103907429372421089795576,168832483729434880553258789318771875325,20608720898819797868480807644470783]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11552704707406429537422020865675557336945118532023859284280046918147850479475186072712943305045227301272443381476451356024843873375132704642967317322274722619618414008149550380025458041897070156737387579357338794982182871983265680005895342628814658696380890197227918029319039077572897981961364714973917679195389465531533099966352347555846433971843239661887278557489091354350311023559910462219340427186018342222985422826198203273429002138577989705235408689100544450354410222723379275311236386640932815451221632499770209320853921807864448001435449168916341368123200918524427132321397135283564276348754039829963133330456664962386141261129610012955841566152946831601764917883207060695806008946152669335863420638964239701017163843212594048812223135331054443369213782770172021485889212273416980850063751141534108248702497872020062724613498764734889737554099999337160652480132630282749340876451559153624204970509522923779544975402963213387173687346003456098667090035114302946061886640706765791365673842977478115636982776053673568168389694927708898010985850032480675903686346696723342769693284012599572447112560011925876419933476770761340715383755027879522808541197608112727385882869841013337971622477259745451888539089945589857143297429673665217237166092228896273581354905957660234998038559934632631335933609350275054543824859753982573130573862909072166333155963159729496570250961610011550447277365485040032088640072149450882462613752343690222093532616534161232643415363717030238243068500197439969461268787618443921291661728336605216016471470522676782983896927309178381613625226553347048513691385056770045024756399352003576696831710981611464804694934345635803920880153695057264613373052702402575121262895617488026271382831094068994663210769356558364950810882090702361449018877406473612526067480142044317755139249093615103623427533823194636440052690385091128929745204384236950218884538011058774411276042453012011805712591362018976974918471357663663129215387640225324267378389871304593415967293347533767850906301823770896659861159628935000722457587358491228510473845773553469626786324641988729123155000028733634018322946856621005441500884266865566274574824150976101861921416296542365146612223939741139814366648330120011975283718076916467991971357337014483472414461384402072436709061583717707815812124673718329227420892239757044077936290827267765600637068726963951260567810252380578930430395195981968590950596580525264459720579084496016403506779762040167956513659856526299838905449797268072845756758297453847388647349229892492729965377714735229955607125908442576791129858144545659184947584690469873442588636483531373425698728795598583588115440928217897366198122053113741252349740134773441586257131230796099363757286116809599363692397376689155384198803145353590133412546496196611276163755189447962451789860373808405979486731970694377254774142545448704298330189431481487023176572402621739351140413798809363128131141787332568929824878838526979021739188750030110517338585193331251248262271649491871645948771250406032114705322975389593637787804573821507446479567566404048760554023552649)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [307088411101201899805122182,51629113479070927310148112663539279990493937463623323770330766,422944693088165829163691729745744473399177766002810894639698976401,3169263123504034417097611058835,7356726974154655121021851153462053985807737658148335820438,256319134469677043489349271,33060384707474399075993,30831481242412103922122629107850906,252571494337839955330118649648293781147,3367459272833249254982841605789,287758586387072645086879391,1904773562742534361958395407200228385105765360068218798623161271208648939129446050,3464762920756131668612069940346070810197185986440819663018303406644902,13630789516704225927292148277976744,2268149173217337386396398395051,308312391481989175639514796,34481304688683962324103680413310637,2297839181240535331791886786222,696981372966730681650517068007221502975663,10142324010852117916111627854061235,411053226980487224038825654,23123185018779166221138430469643966,22717170333585490806856248589950655,10013486391717028854864390305014045265825544956107817970555618859016985822585640960571877111013057,276871759855834540557344450,37192869922289237237449,33797822254624552361675,276871759909884328860098252,273244834714931881091112653,25962752021863400093087526422355663,13382069657230765027853973417681252509699940049,362693684952237913229598419,227305210955813386277002964,32616690140372225662678,5709682301696517132684382637595283649372757724,37192960029470452227806,35422018535405181607648,30698553024673011179235,51628990852499490371217557727874363499949391183836253659242212,270824178341844303851298533,680645826161727554313344410589044968660710,26861720371111921393383,3927605124642086632,29518339688731844583145,51652612997558112591594,37635645810052944600811,51628990708809033447707591146697431783920950665634396555353838,31436639006588096061169,37340461887071689809650,51628990855491185873116286605208312048818682998197705507774197,36750039923142027222777,422944691886563602003620586673744793187194250508847943320958050042,308303831273890294772244219,295004614078322860752019196,51628990873447924089900054705946899859146714051388219499388669,264782501767774642820325118,272040041236183747312164607,459410555597559907776634624,264782796915679820830973697,2486073775323033812326495166210,2971186667866548685143282327299,2812711000024906160495431032580,3464762926379948932901491261515240491512026937975118795861119051144965,3367348035571725408464978878214,3464762924773918239752462508708745272293343437127482521384075830140679,2812711000024906160493820419848,29856964834787577992600495460949769,10304553583165017636569135665094410,20852614966144051530118307363593995,28383337873165919671942424957834849705159069052493098323763721531068161804,20284578701906152033814639065145101,20608176124192823071773857920720654,9087618921352024811390322480586511,85080896432395979681468193672747458320,85080734143368688331677951454622818065,253907698650631607918955630976775790354,83085512698250258351621328679371317011,166173297363152648434486575964558794517,70456386216586847059251190246918004502,85080733846238899944036504130804293408,680641838234351290371258127511000225193763,15612209517943605191394862202922440310777487140,124232813523199499542396869181042300533244967460645,23041728506159402204740819974922022,51629113479063984954336115634430352415065694632371306219085654,3464762915934802602365764397906078485139547383477721520206086306439008,37045548195469024042850,20203577843105996864890802501656421,8118456822332903153371197981636610525114179443,488421675008220972444622729,2476109802076023411418445225867,295005056854243619468124044,37339633152170874707855,422944692671216286530643702207606922917347497077324191314823651225,1904773562189693629776198433605922035866115686001990839720687687250366104245018539,211586961295173613380837292,276871612173769171545464749,276871612173775768615231406,2816296126555386787026307493010828271498132761095649726416888640612167950678269881,3464762926380929765967336680290884471813363299070285609806101050466234,2060175245436675725923904266178,70273740640532205542436717722801119714069583211003956409923202373154837018105307783610422760632524770,51629088959154330844450695755987866941832729629043534116855782,19797493857452180447151076344537066,4715990917633945142276584611485838479489505130727375754730669023271069938177355820754612276340241043095855103]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1130932275999597760383525173426007725411324183976792200513462641091654788795951948503625778307104803281220583072745359462564951038980689239687179443856484070186404631615769124879998541035528200548322266121275587838977376978013208809596260638862386427589020457721634925139927187100656294731028359353505343838424826897084564471242386469278713238679839936783883776740304825600058033523321428449991194080425368676186163988171960708626766011111545032367521320180741035422786593205079540599259484861117582069558182703722645021815562871601139423573422212073876690213091792407982747964803360994961140068555557563459139414609405373804911674446620484813822617333110460427932756317623264921822718476018992990435521422846145355648817802077034543627110160129779909742654475155051999015810176520284784966960026298800003482261141148229026096477717142272890114175978579165015820610885575810837924410585637205423471399613739010001765797498820191634475328136486208291657763395183234893084764021758209284273070013331214504475217001333417258356777003591121843966232765247389398094401395733785070098369298610386673323475023288862650753866902215056232417480896480822752351517009280840565687367458847284400610983662920812612119470641198558158565132638341651145073865134175454840492579305526967308481554347600512373543921521216716292943411755512410598954733246330129010508000305189840888899615429611461804774997106971464007052817785135965600331657337535060998221650268579837985230418629445555262558931138084766736007661081715298086420996951638136717984044250960792401017969589089102857504954536096990015413866873628717188353369714632811530402108819374847737722096079156660829535289768201419467988683361961647202193455762355196296594532348314514509671170873818013578729000697503388485314435159973827424038064635247136407090924202701195176902782667813461284293767359395608300249899456764537272157362765584787152660936277927532911265937160538870821472933596812629360434973045964702799541288804844649203306910309383850516839836632216476608565531644978559317870729359430047293211038323541911587318578407059672303622650546056140458440453307277022226806204454632608777959142194484312702242639679620295214654205991038569223726926767525808704200929505627187747011451510179910439926536961215450973694041213621087536438471497070683056884325217612785756157213114958573573003897428020606175603849390038526957837127456195523554101987589267789629712854535311999427452887735618965187377115310425186071566370437287257324252246607247878919101502236428531966669135173817804011185756529212112699077814369478200915890313612831689093698566827289780258386680230778652638120344840254472117268743694477358539645061844227152456740473324808386849601776422781247382377637486790781479648871580985525775911943106015871895257218465812546905335075132610595499202613632625576469754239107875815316263646048380764443287490294770260087190581881404982898135681470591750234048883224207229560556928264989021396768353282351189737329139946700716929602770616172525495758045254460741920672020185570311309690823841470767076274710574175915228684966338201525948711767781476688815934442919268673313761103174460064669054776517844206461328450680561)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1355848464654430032914489186975631932858372,232516304018746416304742602766598910262861230105281687539660054552051448717505,226095842306254599969644738,2268132247813176961412035649731,6302379023331949613518808310096711247395903871103341076676,6302367041576151349107082220896550836642860529368743977158,51628990708809033447707601780521140542696688050738670815060233,2228535088418015971499210842498,2387032521352242677289356566928,51628990837516540737675798496662295614847904641392750072078780,232516856225860608636778686716597063134098457285501820137718787546239707554238,3464762923970351036131204361325825336783531179179829087389992642060736,1904773562190286788099203777148174434603362180084650439357225585378892181339546052,18256347677705395673207877080129991,3783299521305122785448399151560,139218914705001432183320073301995660409902207640014,3464762923367455030390236757336799372332598382434618966300012229599698,15603904977130758806409107762701170219888753429977156705578787489411832099207214178780,127827189876498141981460132902282262523458202462656308836541952995970073242509387477066234,8730100409857842540668556871766512567454606764597635523071]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 16026469673950169530505780451727737295534889796502887544299201081486008830740524827695103616666823412793771914213581422684843920571944239550540603947715755324003654074681344761917396395364368526057321673184730763341917664430685192365399563143983000374567370856230580016443335182272389044369671105375615946445705173719872873371407040672580080560904418380176102497217243037678277222119062179392138005464038373252560885152479762717654747235273130235681868939674601240453196128567633555573283885179349301697062471084964692449452427504899679618416862812326666800237819831164059182891573022441207681940737397762564843098629780236022844823340352715539179332774753258247957087407016439080267983878174042044825359010743111094230204039581798476657434313424872014722252035567610517384899696698842609792638202885584307721450442158886006495997164963760439971059267166317960113139551550041343948164946061855385106329042174692127294335523511794786217548678404743541059712190503278252448575807711814764081300569972300557956539167958653592175289531772305165173263777784708431892469899210468861499902469188429365588562814510225767257549760715539486714580071656454498785025691673890381111501041903272373213325221755179160156015678007622617171277906827015547000862417712829882884677200656389073310736271001741860767453508377205971606511237389341108181545600591748749017935855073801193155034381718776245403092813639732994906218637304654657618301107542429440647468293371302670021571092053603292419897108348074254204934353182462957369168144764764927736199365834646405565184304162407480216140925002172068311051665305830915935160371673568631461341540995040078991252247776630521292801913498087932751897819903688483231725743561670908601239256822941579940116263539373546094001614738693211994417655680922446975845657333297529690020366031022331520866073329344726267806418995594176634860939089277920456254408433340960111355569418888003128486558290091554770273485854630041581918503667886954205785585670885565964192767651503031302506014633083070587126924106496300628249249675601305421318817903076178479341278392948278855784770865924857991808731241354778873360287741967781916553794863257828312472391121435750157470170641406102528996736575720988569305818041426082840389649890614831036714515286441797579958261227137618315667318096537733428927915505561771902254805763384739984948221493750440670337703784624803698601590564059118511071969122473176459144195389824843975591254821758808714705004220169234562477256801573675735636258720900572530990908221028039006371449786048147917929931039053514541397051931106224794736896925047677227844008846732119614392360431256860158308124454694447356591908590000696733149188456737331760333358306620106424025249156354541552558841475707712376534665678241107033885311546477506750186924715303369264195131807721649665840189389840197603447984385888426148976)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6302367029883915215784619357973772038903404303067611308713,769331912827626369114333199808901660368174598134342314,422944691886563602003620657462447377544659101980864427538479227564,691534862065506381993547226121776928301893,28383337861639955118265958190301426269759342247653014917666882776180990828,15416364608281867225941056737026925,15603904977131090157635266484945794903474715902255085503521381397942966530042013590384,232516303762580840803559954608475304438771595582680054352542914158913716659067,37488107697127641097085,28383337843541011974825789317562192591150289180427478930808303197755450243,127827250703500170013662665220789176098515139638386467369216263084380353393220297880937365,8578337499931447607310098575546361858700865382638986718745579275492482579571607722414255505318834,1047160339347100538001721017522749250329695481279173188885140340887906354122352107458709595135]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 44422440024250929592267228258720621932387181423322531166693598181196800327739975757197709553341642536381720626388014356443401545236830454229137430271758654936330476900035263742564592833610710246480907470317215605418779943062071598052225183258860913061298235861299301070584866636840706694966759084544911005813863150974775745053663530156876127478269321780977393246161831298884359062491501132235374842626291420368940541893657298836024501342575839804995119511027942497650030551699619215690739373594445866756394527500262209331927962824443211632267287507333981884113609229804227705059961426941557640818061879722318577141771919094599744741602973734617239559494824577722887730455493545097726282258406117154211460573245877453109193053687588032579742248975086433706363028453806423850804257139968604950423217043828376201322985515631286050542665123852244190712503069553238598520957001564837003949630186757445697721948554918371510196173541621300930936018955018255130976873850630306434151052832177163451325376841606009691537868246603293487711921940738373269853475300432210455896590203420666703663330596915693523964637784209615750863215026202607970847806477660208152379354592283979992490357503026959702985414628664889146612560571762597571047081290824536461230642075919209147182828329748364369972925488360939269969053576367270320260365348633471062323202451797244490830433880348321718195171904203524571542013678314270897791155924863921998815447291202905202376313134801420510137449019128939161884443352133249742691952231631391962841959151468577234362688891977950852954077404784930258858644789519469680422992880714009127793208138917464254046638239637544124882840819312029729304911851356905068351217190661479848371499114741474265296664504043407559106484339024715574750309200234632083180798871758152278530553680737505506575129193618500985252967362163539325514500127345383312565618319267490952888486286273310383101720100565649168424785619809009669537885387126377916309644363719795108093308489467672239343001129940106719976861364861082615115933799387399244326932107776034600057987096891678194390358877012565608238031376156288280291420961704759081501973113970003885395188573989482249699825345219831861666342813100075652054485109077374483309667547746441982943754131503381757512672460729078424455517071049510834265211939469590161730723424442254759533151068712223289515807954163311793869324424599376352362367410850557288783335437502696939987170645151378199382893957804264578109930765531436159961947626403894281522481853495563531929555476517078325482234705534082280390468029945788194568837054661980284083058833570618205423998805560919537023774363624102594857175456213582869377756529428735267043506577549363566209259673217722563678055909443944525912898665761164008766245191309831643362911107607513159230532173066851747104852)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [422944691886566596985895591977410063643086293678746746193250788391,461847149182795861154800681,422944692867474494638461216725453551764018550591252570445192274989,28383337843539404914163926298974344444063207999943213838457101795124487295,297428959638095568348947585,3783433712218764044866278073474,422944692793920700103217628709855065478809417665599252708446872707,295005056854228226041062532,2139382856949714265776266060934,696982698705854903083654755735878830335111,3070244840157428127491186435208,307100807313395377035977865,422944692695736215184497923945328403015248711939054226355312665738,422945697620635855204852270427965150762198913902356737214007649419,290167877313593128732337293,34536502762275232359566,35420883443539787687059,3070233967941727076852239115412,696982703573930319614703542606306934039708,51629113479081157821609428983966854361310609301264176979551391,232516304018736539661395748108228408497537767731867086513535877000195512116386,1257898208186355214924024423587,1822466577016127052733388956836,2525695107773648283055474549925,2525695110135119790055116448934,680641838234351290371258073467804696749223,3783299521305050719057461847209,25975898278440523244715,285340734711847580704875692,3763488851832612035582506214574,3763492480381246611295070233775,3763488851832612105955277448368,2387025266911683102404143883441,276871169560024181851694258,3464762924773967288589236276913280268841651859230201193802035249456307,295005647258153567937766580,270826097595949486737204406,210377887631196877067920568,22433835080338885354682,290169058301530614695240892,28383337869867477831303222973453764244053847582290835489693748333607036093,6302382016487302850871107865422110155335085587612014912703,37486918810581583504578,290167877601823504884573379,23319422911065019688133,307094019776269566512964807,20203696714369596246749858442814666,291385954105731089848116429,23041411559657060924858603296433358,85080734143406172115689785660422923474,85080896432393562271902303833058976981,252572792570564107244555602068406969582,2228553225847373301059013879029,165507384884957695786479765416562304331,51628990816564453264899974260564103104874270706749951670396260,1328613907705057730296254298570156655388007,3464762926782664366834417953406824397881428916700483786577152662480327,302267762492004617427723722,28383337892914184267406683383047467666439520180471853139310668150651921919]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1745972491903800034988189701419815982959877838876534498609394079953953205270674282888755465094286547365460583562357320281897223825888385581139705432898293169223711997503368368548103765791484418617828870918782461639635819107012591896189632024655409189808560428660791034454228810818473971560904359549598842771576442630518546394319246827818361190590528794632379853021065202518980855970641876390224265198787355486615260569263059766945458574248578977701401735845956231624483637942274974720324350049758330253423553526480031900542682379848314376043433876458327230077869301408844636272814091165223873818356249361260134855686278054487482707396324520760929483979999237768134688169470000248242022085916189089086735461020719741150687556714474996708503000362070876032491575316587441347034015298201435223094595945747469438319614981153283848883097714923191615267405451566316818720512627044862299976370666457989816226044248507470437538786168048432832773054420196128624234680485011482666207515552655628554317429692552336183383576601637805978856375403857217408166100946397598338848291975572238439896147581068609716431675813142681809139798122346164361180598231076928246865092989483118631158422911733495792136873330200523522937328948079035686397057776909931188991598880375792120994732548792509782923022215738536162519472410625102098190105723925635099028657631803313171264491561303672298133799254805792066615604593534662057591876319736048039755432530816589121707306305973550883921441225356266377372557347295125854066807378335671030837398089146950633269516835851847061287502173172397892214251034777530608886758916524711997541121058687542920089594544799235697037245759107112726504734283328608669259088254181389615623162940490396462105740790972693385140445886203715267320311599810242775131603561088771194995882801858952382647535198282912670244979384912086496291146959052788026122712003661322238260566111798512104313594819527832827974019077512926029829047820403497462162996862880422093854648234294573941337257485016478987814971362366047082469145985299237987138808445582703108216691221207924405866485600186893504171040258449138707729338263639741378851685180349075338648354862389241938912889520964074848616900840875100088046641666799559954199999227878212016930646439647069615403217293146650963442541240453466737661171436687759231396784159139248814346257601935917612186392220685836269904400486911145401460542243983051719284869716771851456027923095983180266124154635770757162837951784454801408845957835636194740520262073321096430425152087644827895435966226274855112630443092245241782961110720757457676153854536816425272773341311428267526277574266921110565336609881139579251356842929452863701592247680114326141168800654871264004293123250123735474300639165802150317905881059372239193863148448933834663927721606395697918606550024121152796179168279524625052814317726143020815371096101544972382422437538900851788015822825065617122806678298697424126060129269260952667290995811106527117344546804361961637890106541330326960251908708419395991639047245187486960785959176592760004149)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2297839181240535336186712073744,232516303614274805056830884241197829718434901651173778324992829510146304419348,6302367043037652986437985139229016492294222430206130300591,28383337807337300194211099265187150512760624636249926499851329835109361329,276871759909884336914474674,696981373372557189079511717144487114221237,2525699947904541684425098733239,227305210955813391914641080,256315298033421641660540601,29074987333613395322560,422944692793878787889433197917089767130434463827442312493698819781,276871169560024183193872074,232516304045709653981007822113799081437632306135305416817450237800764203247344,422944692990086117105902708139890370607138119513845875727978637041,2466271563903627561574280111860,220051213172135061398169334,253902021709162212166838007,307093872184388361979373305,3644650234838854613822638237435,45749042318667342391037,34683914569881133917955,3783299521305122741461758977797,295010370147117773816506120,191031531319292801675962121,270822702007711306288637706,232516303587314858389631201586931092627425260012503545149661176414668190787341,232516303317707163190977325179315895522915479387171250399703470600317286098702,640152901788657959431730719601965843992280998254817921548341618447,646734920017942783600350596332195246418316727388038396666312566544,78947133791252781201214672403832427541298871358068728905246481,232516303317707163190977325179316073950655139439614998005532353445998520051474,232516303317707163190977325179316074015997330067835065922828162313528279246611,232516303317707163190977325179316207820468521251573910300401141789082691774228,169105504284304589091636373473261628162112260339170891900001891937107318453958266002286357,295009779797226828402894615,19797493857452180357076884233922333,1904773556778657080860486247874950531579748241631079837165212532299073220985956127,56377825827973983315744,183777976978065778931410721,28383337876449496060582060465144274160942040854461313670431449898889520930,5709682301696517112872505862614485828574521123,295005647258153567938291492,218841106670827722264291110,210377886208054998382946087,227304768017763045266859816,1904773562190313784251792591501489306921131882477582727505759101062338948352616234,32765309057824266594092,2416686261453242209030447605550,33059159596418252842803,2466273990020326920764349261620,1904773556778657080860486247874950532115031463269368661236080703214911445218305845,2466271563903627561578576095030,2466271563903627561579650000695,31732093114755835897656,2416724952245188803124070229818,3549170796561999676,302264220284781517737895741,3070215825937757376390993782591,365111831775401148487542593,290171271694831420379244354,31879288760580645824324,1904773561638066225199730589410898735880862980997553568804954015206408523686520651,31436620943808122169165,51628990708809033447707599786922823015305664551109591355533134,257528946742000473761556303,2416677798529620899475105621841,232516303641234751723981524035864755569800648802860410487502685989092824360786,15603905004272732266519609455317458924570531296023196449581206150198260357456829785939,162180582872692704464125499089056638805,31436566948994058135385,696981374102753636903678039636835883296603,301057360662522765765617501,1904773562742318659347793532329454085031057910598605328077394661115698046915487589,232516303870394298394761962290534160753014198771931685479295166574700727805800,9024387426292149115675112204876121785485342576423749035882,251482546107898733072394093,85080734004727866412452671871337375599,374784271350003903954626416,20852842771282268052897047068256114,696981374102753636903678039636835883820915,308312833789489383155115892,3179184781838457049551477843833,696981372966730681650812287969995699169146,162180988520889613789360639127164561280,579274657343784501690655370805927760746330578144090486994442528714,252580904543996712395385896879654741966,310731571484983089895057360,310731571484824755923855313,1904773562742318654407061525391032642966497477533758119832952992453116092132272085,1822452069758609631605758142427,422945898487891386480503183986266680220446180993062318059081869276,33059303885337755953119,3763492480381408787072150284256,3763492480381246578311063054306,257527913670236370182449123,1301324851839722949100497405129963518994405,232516303317712100709010161230370445637408137063085000232784903065490141652970,17282643431280419404746526927562732,3464762915934729027613660425943259946672709892814898799489470159562733,232516304018746415701772974380118589758005772683946979944070414710484507731951,1047160340136391285862020063010052664785174876647664518482607534297191482745761266904765212671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 44286036863036058530090938734635478152458782478328414824872752344347159566803450298629867189397064557538810230164446636251164480037151230208222700181590945240478776971711755689904321651293884037413561054716005561049295310702053855073452163711060048140035610514876972717054759107333131128076931030691197990281070934610554106926013173879357463441179657732920209085988386026287228182526629304648589159622565706961439590111989248975827543557876598778336754640327916029717188592299214320930721151411415640438411537172064349295910813119806288779400787056761621279394569637621321421317806375589758298758560233037882392058762992492423550196702448829675633345454701358309382968168072979341404220923307752376621604162224453069057466278160292943280045780948622554152338019422752361187506415204104941716923610906351291102858064148118239408720376140038464311159745219816527158616730610077694203502686073727550478953436010457504854098121480051509613774019966334803576474713282100281409527369678812472243032887755794277378394934860114552975038685997542709164343824078245827167550473086057756356814755783038989370592104325412729696383882878340719249040230341783954738836838934091685864429709204998118784868920288402607376408518082935093557678181724946157376481800755388989028833298426418064314494188734842008147391172023059792762409640924740964420754977750598790056680124051456146403680341731449399277488243942960899149272111063540123163292097742285739462323534540863866548633601676437300664414023535610850189938696400069521304436614189367362320431672678696502864643652728265630114467503907735954912800595730035996458946991796768085758026347842360003897314539638406568807250453501516664937188275809778376379737508747520464630960522621236897583967906035720531969495393898776631410800858634045746990759872826668655140536286549354918832180135010327430830683000959096364490215323608929098519110885103901609343135140303914171369982679813652039662869631458039094105621438794130169363634996572542733390985624053168681580634992256790215979437869055518925606057725711516265100800526376528170514683884304005589828357286283614595796842905665405331674972091629328143191809751572888049794727408946143431914818433456973043535235845088949128313090770637448306556642363234692716096207832240576052986409539554795150399496911727182643409525634911497485149594787639116599833054377203662732057449980904084700611703912759683082760055305252080904542128984866700090199982170497718780775292479697043791912628628092759594894211249936694293067076939038743321199938368124150183641724075196822944923073188031016851591170930034008023238704165172430740905188172416108449909927148616576942259197797330760674687017136816679852238703697064934232231533928024466176384198750231499617806860834441030287430155048978474349008406450837064774363809343317415796747653066674579235841792867549090972248470789187305723374520924292788321798895180993458673921220880723004019376988432109870974107278636482244988084750744186506106837406802714152437542073850002809788508064472909212802339392473678136767721796104831385598546321814119498553906587854967517296692302458578914170540069504543581705945981569587461721622663651847770190310189163098868947281981271318966799881690570110133112792161369473687781917412)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28383337879748540895378563627364665370093328432977195929764510537542969356,307093872184388356607846413,422944692965566178952064809080047602299604209327083805882671081488,4050684888052806204461914269758,28558900523671824005078462306887761,232516856225858963534887750599034814429729635591080801572727402767050907494506,85080734143368687593267697174912051308,30911659965154702896475837209028717,259945322245334287285594222,232516303830008681048837445832431854113585985169322303943235029231810095523952,252571494337888312805841401709893789810,4107749086650345588,20284291498606783696259147874412661,252571494337839955330280858405085030518,257528356446190115055904888,307100217017585012958996601,295009337021345646195943546,19797810808792586675075819711539323,31436512846421143693436,264782796915679820830812285,51629113479063984954336115635160697461648366743681254172829822,27747164064665387051137,26714002272551601186946,36750166096499361032323,26714002272551601186948,34831578539479455082629,272037974534283957713119366,308310325320560923475388551,295004613916182279050864776,459410260233429169751369865,2169098254481609867387779131530,28383337892912175251635223157742725646672090787581431311453660259516590219,422944692867474491715234907388406413181583395895812968859594303628,10385831768339709429784969992775821,28383337879748540895375564260629453024579444841541420017116167023040047246,10304702158946406058651975116925071,10142413171556249846133802480871568,28383337843539404914157939622669414836481176930260149692987690776053852305,232516303910896756005826487965197599594831906860052925879510825922841348581522,28383337879747937925747177780308948169122023506833824427476325456099059859,85080895838114635157125884663571359892,3464762915934729027613659578264469986248089423850202458687316129917077,83086648671663730686843616574586759318,83086648671663730686843616574586235031,33797804233626825140377,51628990840523947605210509819884375663673044578140379413391515,10142324030199653918879105344383133,422944691886563602003620553987362058868181023126437240466102462623,2466237717670549623838492698785,297428516934256595875506338,295005499630151183516182691,307093872292432967836313794,31879811224315297179845,51628990708809033447707587156660407576682253799605120566995144,3763488853160777663870545045719,1904773562521637976406499849763024398927575042126070952240144241808157768885905624,422945697620587947544325636899009415969265259899541206148355893483,2268149173217337386396398954737,15603904977130758806409103342542518977703008338823029992076363765102079173430071208180,290167877601959860969416949,11463966107086838174090522031710536336195496188,2466267936535782815547246520573,220049294332229100688910591,696981374102753636903678039636833735813391,28051932633305237220046108056099785685644597739025587279032274769985579287,2476177510334555939558418131226,1434201154893723738311182230719680676047584298474441013162827578680413607354007056056503413022,308312391463996776758847775,2060145019782139935793348880672,2377064925607706072445066193186,270826244791447953365313828,26860891458071700482341,28558900523671824005096063351302438,165504139649903510538813032191514388778,85080734004733911041550745019358292280,33060384707474399078797,10385831787687245000189298854504846,6302367029883915215784618952355325585662604571282299070913,769331914433307249321043107800321441384052179497560514,696982702600533162113296851814684260575684,2357267556681259363555492342213,20852783346543937684947298684774855,308310325320560923475487176,28383337887977068018196396789172662050005296265196184367677542249683397078,307100955878227854523050456,3464762923970449178703909296610699426899221189655405921743202757290457,15603905014225050822119190568043469894331268431826748935193758505743966759712608659934,276871759909884330202278367,162184396035038551722666573627296852452,154206675261193696308501428277889608165,422945697620635855204852063532962587184046782659907077499792566758,28383405305946696702249447416132059769181420645998227795466697451775109615,1372178030014690700431265479841058195188213,3525793483662492838916586088951,20447016290455841378974566117943801,295005647204103772118821370,295005056854223827994552828,207957673385571111071525373,210375525024800369421003262,19392281477092931700245434200140287]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 11988409736273170848609670389660064844512788856051208187009420092191902286858951270952127438230426168159239760472519310552955242280020064517443114368820562861399392620480900422703774689605973892370887344765792714815967105636390835137712030424702539477257116994542441436083165324775010481275243082494120918869868939052079392757199813721958648622694472518389785057671138217433396014140589564855936839671395098585887030365146429250329783269335841396994296521197218063815710070078275004426407172405574496135541902634489674950765311202881216112012421091206669688414074088965502090855166151389510751968569268354487300887262340490754191137079271715836622631433388235402619558462321269644024116038718034824004310309925613337388856679986290487154403639317141067675187299471693313584357093804657753472605001816588772404156931580461074644138081339720788365997495568039067033623923590669131030011844394446427481760367395600723315778869622008324812041229699322446920267155122174874882102635402349340931415223116383049518320252896774404641677146369840893127492547444581194486042460628786751096030422156326265582665856923874361102122932444306739464230980094447768613668016144322485543065981317271438319163923331574706196330915350687218953464230117897791570037011956956376869730216726025093670284319152673167924785368120378462286438912952780861234871461759836021432480425191675530800962551752801916591935583574785563278643985059671000742513016237247265455968361936534481060185407584552586368217846262740928499307734178808915634464950648044904022575509908406270571211080312553136572164909747837822152837768393483107559125021517074981077024539291880499407170197813793267635848166805031276210764317274183737977111954580696826885916337069564207295687470969287701151215834595546020366495037284505681243770573486532119174631144076740236905228991149776795919340927562937486613032914584150896120506681407255074559840174604836542436041265221610017547357482975467618405713370616454329665316441045869318230011584835241901470349065006472489429250603789194419263415246016979613027162466798811729988543586468455934777424212417694023961459601956750114859469856069344162586290599931729628133207141408893114490177781547087867660651135402515933898765297049995800974180567018855539828298738601162085576065253088786542541254994656555296893499243430325731612035541810125891932128019795677174575166430334379372319058543419799168840060046741855651041287757850893453659856600425625710650063242856359095881500433957385896158215575821058285304590903387073995048329227483691141537003833097211073331092154686736149166140002441220910661924615923698933812240228203540312974002036225143418268815225195708182777093625079630572614214882202167159624144453083479028791063349289523626592818023082814889204670702542755366444510880752147123068400181802560178789595089478197557432816800856364543788835920202745655620113771042121853475509053925870148253755870546610018500975095558923072259365529417910452218977078995174891524106535073550041236603713628174864593964242259052222848853054334603464515059063182269434104275557880845286731017245770224112040001501848676813931409789903795439396686664775974729181072056112416831036028070763167118488727899527700579192726302141942804030085820264673634125164871363566914808583106943318485631730118887965065576)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2367221859996695764190116358656,276875449258699078823488001,1047162827056100556768751426393464004208490487735651943371238669650092446117724042687532673539,166173459780896683451999504693614684676,2297839181240535336194228267525,30911660040108546434440618560203485,81853548197512646098876070337838983211500058880739,14273696614719110134381390694952434226563033830,253228319048607898755269169909230119687,422944692989975359030748584745478734242836690384426794958055189272,15603927260781852284213174821322366805785172547435727567266276714811433038926165486364,1904776276950869257796784682000472412795993694990160952248322880471595837354322740,28383337887977067110944069723584753030497939758155487082105031751069772625,2069085621009077348776968584234575009327966,15603905021461945647982315599991924512055716933141531643573620548323343437419944782703,422944692989975359030748584739496964843178764193465449222199225220,11151673993242281233981927000241254135883443079,220046933004872477789662113,220049884628039459394694055,957903625628462405633639531114901940245470407496870831,422944692989975359030748584742820278251266858638619180837494500332,1774682593840291061125813409465264294402624668819195299747166248307442611018735603805257982239454814222498107816032227601355794557951]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 839080055997977138636912486166249153578083665247948862972669283233489121928749891787484535073387470268692931144492882853898624503535639886770967308077686682303880017432531342255362205720232336743114399279388278657919813324284450107032903189480642863131929470060149852498433022060217919738814652397421647290757909693355509949239059139070639307365708448375752349734873805301764856978757262841002895375641313389940333369957694764863795850751627609944728250078975264188697219402988040944825030522583890954272558358042994917567708781170785624656259919716584809873815666009898681640467051854670408627590108251704674516065485550617012286196777006706752684185882570369200818609922227857537221473691238135346903073620264157389017480626578037257289391186735314175421957093204446758563595220248605755354207260427955932777513109850998184045800883878332747077971987506316106041766426256062997192564524767173157394865837497679926706577428124660622415194333298290380984112321780330185926645562060839330120724790555119115727071162525020256265640244642663028820677726816164420288819871066890392420146456290459544043357370563243279929306569224869571093158198172177684998551738717427958495721402535144552392780345524507960306737643696538620933291254216146527948327212924456292279265456556198848595454804692623851572286237188856043669033832060015971623406547528912656964128397859987032686530372252864188085715730925329133688514893533654394325536856089061391028822093115840273581129763363365175606989515148346299998575929517867618344279980532777427180139646591582683203791376202120429699169897868039841244910776116348087286824935751330587593505240222837889064274487192611505793271490460434591890543038875870679589170294738767987193655210962638681504305173894097727751673196887434518632233756009171135044898657819428375179195673069684932518195081094550687444905736517274511213296879931363951506405590550107024164155887282045917333037960960389377597075045644929356256353085598255645029759428130262240229292824286709572737140699509861764941222105104065195172512801084911221417847860229952406167189774353909785060567536189485433194587908501310591564247897602334523396114337162731018457520478941545033216155588603781529358064441489380100820452071917361615148829181280403747913792349168267207325168941912824233421857029269625129428008244238833357838884585575139304447125203433187351517851451301341542541685438530645851027980204292634331183682794372385211649514370834015647324158223099765143664262602406241612804629059162542660242370323139810589004741708175757095260885427269289058142065325787104189866673149954609403338017937740751740551714210609998251125718865280698013722737056468897082473541851801898545111701108141205933860578925050590156276689783096670113918412195474252561304908337226521890352204964664678352193695489864450038264808098731327753445201565)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51628990843502851444183176848083125557357683428678057799363606,147561671156641343425593460808686709785,167502768866715606147261295601824967706,1372178030095919432084833139194510875667489,33797804220431612357666,1904773560864854893896758007141454987277414168523710697469547170840657056435711012,696981374102595161235098221051679571749926,28383351381112830746296635208426817929225898754798789840212986949031341102,3464762924773918203826559787635369649551018356591236388128434749877311,151546921076557315087465407751392013388,290175256371651340632730702,3070244840157410102094338927695,253903156500141167429844377892826786900,51628990840523215204109473764654248317916554675562626098834517,264781025523790604961164375,307098446130153936842042456,252573928226992393530623672071119350874,6302367029883915215784618790066336990712733182981022067810,15603905021461503936216121405668568660547434219747469027144261379359219941237001727175,3464771154907071813598588594393817716181864289713402697669623921159421,28383337861639955044697192762678967333922017104640621198120703694983834883,1904778086533655260231467511616778249459106750246070647072213639090456427861290276,1904778086202250036840295110679509436228959922714524150874223025556191958207999276,1904778086202263592516681014470367128341326439540343935486753328113841069381037391,70273907746766854625807523547846835540314381591746908876439242806664274056519096325679778144199814489,1904773560423170125496438377185364913878744943598264748664361504173845005579758960,8578357880736456214913202241170581731938683474785448192441277491202115754028038481529598638992780,70273840997171484531245532630706104788953501678329466625837712795000468660522314628778318010673704344,15603942082168832894922752349438032264249636990509984107002048078502351985822787349954,127827493537127982817480821390180942165404656229094971110271894681673764002333041099714005,1742405908783489147590041849003479107808728,232516303856950527165857552360635164632162929664427294792544875895805558304218,3464771154907071813598588594344815061259589253735501618612760027770355,273244834823031467629719028,3464762915934753562508456689446274805398544774415890851920332624670198,87498607328825382444317905665835060762037045108575403922657452059521126214475085570177437140832398840,575682483994743924672952754498957408818027654358283045593310343379113533253175442938172628312064969846271]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1208632397269971245168761140190203288060489676821932201420978433707224827213337550168211597525487839494684383623977315312772276846448090155787826822305947728354257666635869107451437988924767524043041488443462232544208988373025009140306024362309869250254078772143568514305516128664573515352044729898522745632753361922474561987764093216793973775307810581579494138715132641143695574493765133374239731087286146953999665350086287447439105122893503733780985905172078350243788400494451227938091356967473469351536137908572733817197283813599667498519529781355858535382530740388272071393296391142144340231303508611589436880950938871392824202997193089420510508520799801238016634615733383663086465978694813195034258141326358516517168338976144830720390740356588778245133444193453310981480921087478414863095384096424806996987955239715311906766550263311768013180981209446855101699917658489731096527010785775891457882466206809946158297700097520664779433366037969620082837829434981380415321930513640740067292929931993031327133614061989734667145452751964558875653290301357250926668555595401431874475708728959096070976698885421117507940587244615289747555420554006875659074343578051747356392801806394562057461159191195428156306629964350412577199021139272474676646887345048998312941935125185078795744030715738044552545527772926812688728262669815895691745985918142314881762121658150557608785097250325320376466272547358595343558503293090200190304551545739314708886649785442052156523416142004295448091861997200362620414457960375579527681458081098585586578521633226437930889264910507132394736834776824900265315823256891483747015286342822854952546409623828047914531523346238406681890142345548158278400501330297149013771737338516109827627615579050131622549995163611561673900827927628018878140723857663478054783993994026556240479151117164405449073333729159865792364554493427540510849771652019627624201146122478640219416130419517617253197676030739261154345296546406420124314299399342912280984668896087869059913070958129368939624447093266066974155131218806093891404209074983506021411271353305979833494617732343037197480591564867434031954199299354606652771025313413178248450072286814807211439019515868518650960925844955618993521444780289958042555075685301207373141556565704107517067620777084308804602172622283730832733333293395476940210027381230609510255886230264346667857240883069918432065044299521509787956936129417970815258353019374568237814342793855651012026248988365049596302572753355682088541867470055978806152710237655770266349587235148928008426101813211394728392356702187324598267299266464485881715777694411559491718330423576929390260985555494263929690148576494554132536456112703591630083971565621841237799478408229729448878863374779699049239394914167952594153950298933256209520165325365797874265620993110692753715526400679738837525613774230263527348126190399800820218157047259055986938156130538187435708)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51629137998992638853186563019985291481644986560297202395033313,1904778990827785443693068953489061814245070854594774905518258413451678060962033448,1904773562742534365244985319612304780031608108486530170435257017635994362379677506,1822459324789465032247671533471,232516966653782402794564081236457740996710756719613896554537719250581403381703,51628990708809033447707589152855438077532183427118593693626318,85080734054267234994841383487504134095,24340010752750362258767647353647057,232516303978270287168035431436636732523751267695794444693977452060771804426195,15603905011510732005373424910821141581240717870140496556752026511976640056702815612884,15879393853073314700682974122955655901286117335,116206273091578042016623797275662433777858894680993293263465691468029714997564408899188644100928909274,232516303843470553832282232463301657088657102417174920578406430868197923008475,10385851615281973682930839731580901,1301393980295948676088386118117038879354857,11348478289167598056587594916631110814200777333568195248924843125733246195084034046553757810864107,39595109885167022639814492394508313143504926006508094673585203549816036475356852094248588048065933136280973458969079700065379029645740312986990226980037703255240703]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 18154876374538946012093711543621580952317466106898086614482329134351936420110340951826518010455225051383651549604152798505127770853905982629873718361079163848952219965480544657643508729753616375467934835707277779084075966190439583867266123704623880531874285362551970078312413044758160065326908655657909898332206167245669101711788437788732676369721577223372379383313085257605936210188325972473719949165311412844792660792922906464566551015411122714851642760157714042317544172275481675229484379441440707797636660583578604556273183894024978778522326113574208255178011307213618703802494215524061717609910849146806031076446373158576929365586925356505239660460970784543409305128015208025029776745643680272297366467299519992007151562891976731411521602479775235509420820208565523483990380803280436530802154612102282136229010374591408958908681756512858284723364948014285207666054808333039534186203882825129048625999025356557919164448834583138923885217633666437537570502040126844135142075652284250666280381316066951929926257990136991123244990232947826076926998633348131629848556420976037862393204640757082717684137993907658095000044720579818251527696941792440875495738111305561053454297805267537264730666918000054873923819457002510856846417534203737475404527027550234360053281855613969061722963949501922776877933935717139680672388562093143270634081529903724759781808034464442300678970211458935752013898068760813019078751796645355795664682036860274633204176521505261280763719999629857523614598610247913086992588445116484621117140008631716833530057275438191059157747533960308339504020436133159366859799126134029887583533147526786749447876390897728113725134607414218619528309260548499169150922502245193180600188722742531607238032204231191197799028550778564081839779220763034920354549951027384390588820638854599177720681390738749572804248902505447762324208269163467753016628106446081355015546838404165298794370624946729223955216689774718621419913845729465000564494826909357490299696645687632158505741653725828381878755615641910371726554502709648578873819002130217707335453798349103766058697319309182242609609003867554959211160979180705025805794088980866628034416455004823020924217678482434806420130173652252087986790378707899026270661906870726598055809642407405373440999477055758065600890340132008493140002813499119082584191667922418680245637158238806367580274218344971692650849238210027525429294532007040215139201170850435732198986195221447916963873817959295710342841267570013994056196249249234330811019700197922740251163692882907401959312050244278387989343107804369670920780411590960967156467872214144658945039181714002171588434773026688012852262960961706014014174854386248228964867325127163992631825125693150737489173844312675708365339054453703832564783141640528855211583603357535190818284764747228776352)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28383337886331362593619658373144041692221625025193674469340761242486091860,28383405301007571486109999420076481884314463662899353611474182771649196194,19797731541939723078021076520546498,257528946796050266359771445,257528946796050267701948726,680636519618447659082907559281480765583761,2525695110135119783458046685592,257528356446190116398084505,256321348637542010306769306,1881894954818214500703236731320,290169057905317204532703674,2416730996874286876269943763404,6302367029883915215784617816510639742786943077675642565071,2416739461273719729719708135888,295005499576081594338947537,15603904977130758806409103342591594755432851322614800476767492842377476426390905467374,28383391821025398721685727108428401754559776498498200764741332514489938417,305894243776030252389773811,51629088959135331100125271602207129802385680943568688274911732,1546391966025558247244066780049641835213304,19311132028017264673595917295104505,29856974723800339592255804840260090,523365318717563439670934201137020498838610606023523561218458843862142950594811916807816891513316304032811965881725439]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 10553660111675371031168291983706160063265095557647399804883957007441712609268678700019554855801695393440534073234094994674080474086328798367777562936839096020496341503155551290242584963684365962045736155687448411967983485633958700647524696673026672452445929284571749603600419023983465093079462802271386286820961918596081026832726300143506631365851900058393721975275804701356874682564394105191808975008766029355442188457097505759772580936969932728455966785052084583144651181131588834362213090119862378789987635992295824493718149641595417793976514055323117838356789442881262864174652434453866044928340319746099506366823419287707385190554979821246720788916470784555977100122315368380749050491603448176488681326093205322353775727313882572718616602886914962506318470104378465522228706443393596773565606093250037856267432290836676293710796461900252109676211741592602198907738538087342949767509383683196761030603504609190770146038781513577613999882165195485332675565008217433944516890932862259850267435369498995511893344382174210608770265646396257415513527190255872343767960214019696506367746412518677046321217510192928344909123917224576768524845685451599286100263187039424487715685239315032709870469805552214765824227164837977083865314082529036866833597895332634364255870509722520369624761188170696525706937623309595893831039599276777780753561347785349742872859294648911807628996846669169077709164977392781403008930110304034358321089014371896652672406801610022433704244046024424400301588755540779103035288436780278311415599345301913171490721634281368324512547026623284835430544273547103970936848494451630030584663911447222888080653744791112970522277174557739756293973088010433843632942139948732712154963147159651356694924604583641744519480561262281101294780993571501098393968007631678890909588004380801629267392575441857723032763078308143692245499258593951759075104343484066526577850901298582327256236607710492398715931433490551283504623101786749289172336171166130492403712720248603617688512252807120852348231511916105048022208166363038736317875073207186038334444437538925952075681390434276856129652296213287494351254374251720808878161067689250553106552819383348311521929529827214995891486751437707726863248721131878988083691993689253198749593404444989200061363266806438695873822917640344915241348046634685295756006960407996130394598192522935722150704407575891499467129166607464140832469392045318800204088827396291707798906754925794790835932482901017987925549521969121466843623124330112141933881425734909206319994262335636842225577817513840084913411203508299642676811016373525329043709168203093304165805654069904345638914560004934525720243896239905346888045632392982877776961522102426725428906776404508923945285180418377210139691474578931401099230596184357527426941982900664163585442768540870038962718678943352411377882589567854353833)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8578337480533534334616460038812226736714079116937769398323531528847832492900705874112439851889161,3783299521305122776650426036750,91545842192,422944691886563602003620586673744793216902392565959253643349209617,2387028896198043255503705387539,19797741476890780271250157168898580,20447154954256502023191889649480338,2525678185025909017308501947027,20447115340175244891023092877505172,2069085620035521687802869211678606472688277,232516414514076305054091976427458536262799602095599801510770361570044393992864,28383351381112830206798336966242497102392529473453730549567167932981490337,307093872112330767941448355,3464762925576479907777013759568642093416266463612010155457185250718450,290168910637725959495103220,37339579102378276303606,2505880809309907299473466864379,422944691886563602003620624787364541741195039950028279920062280445,2387025266911773189790659457790,20203716511732324155258355450131199,3179181153289912545830119584512,301058836564314606005334785,2386991415808124235677608489732,2139382854588404916955612623621,252572792530945189840252077721986708231,252573928345834637301749856926650249992,84416119897888222538150001747999339275,2466271563903735654562407265036,3464762922563471074791406992873015997483576532489564523408260307268430,232516745797919057979085523455472440745224360267438575571584885331172644533141,301049243176385011509769111,15603912439394429853808747130948629750881790602030935156024460123891393817374947718049,167502525319324692124102191981284438948,28383337866582897081860010266349329072958056092905593967516339939608277938,422945095018725567624568131034822679346688757999011779991380603834,28383337807337300194211106209282567657195808601727324743792687205860520895,422945095018725567990166553278673337236334468801448637520153588706,166838316781401801363648556689287164905,316485093822038636854611238391138721552907196548638706729703502396008840214500387870192712821572741404630771510981631]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 126518496533658060040092179830337216451791838261082801446424497992110932998196550612582470023700649421809140264291290209114115609727064614041331728710018764762417001363075010970236672910341018199160646987561496408829080929903877491901630827595570372969924656971579402079631604009468453500195992247246493573315265265805092095402936372123681026460747666653615203051378184673899748171896493969223319416419590040530324839140620880709667923419360281181681267293872638929959205154566666457965110682990675149647821095173734920111510774492589958103056961348110281404208773084682062066009277651275408427452306750957269761358925986814817226445957748440350856073087915684455992140744536117768884439251536641460570840606947565198757235098536660134472072943460561652405439850333891792288077046434540729833584960936880549351434790946675313604678938022490416843241871955224931574278851573599462622504802395625056993995631468052045682007569245400007279423380601853358819338198243856700112501276123694668829172198136772391422897628746475844064030166388422282129833086906556202679803190345992262692908200186498943466053180066792519931483700932970251275566605225807689520734355969377673977498589634777558300893706115498512054489741478550433122323799222350667263977712573375698084552872494563758646954730316583072258276773343021926540320769047131847482343309660723792078324262946814986815141547112810995356248606247025313927839182587274003549979267150975430499700505114685188822356619037822983602845157277773704364823532736930217686273131795306758944148015511555879287807700748129461073313532983401441689128934078445938843449262673221860025308105957305095115121106398811581101798700455795038982530055294058518443336796789326077853470617105128777746056639778202400569629115191619198303065083367905632337883705569263171411153644118012596370241688661647379809406686793877813756312361782452298222062938162375844211207932175755512500527579881377707310367528427005090571717269402330417480811860112381331833274195420440879232346696432758779726030860650889947491987262274766018878785481219428316629148611633011369232740003834862468443817460422701684962793739614930728403348228558857822500248211689310091407022905858506527695750278064841548869935570731033321955695749255421312079893059455574041541571714259189754157087714111647056460423489715946223306704938641595123811460061379348073975730602761709428861454081606563077532454291335926778926149279191363086040784049452148333069788976419762644890799791110312615216438573432076056610979018899447025514907844749728967784473910199270141782009098989579951593195638869447188280037813266863009694377717450868206535319327014057462124384704388290944060751702733988902286233754974875244580716147506483452053524916274704549758012138605195037273183367402670064604975201399633241958461834316745080199226703212775529778672761960845908629676718532715218138553511964746006335929229198785253386085827705474717462265789465493689765744950276272181962197619907852683451980805504094631610077407627141345462428)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51629039919278023391670914432961752849937592529176241332204601,23319422840687685448772,85080734143383199721626390246577943624,19797969280834093634738913020621897,11749085873265673540987010754748217904704740766278019319122635393394683541242448092426406525187149,168167626293144642125332160143993222222,29856974723799454148540266781783120,148890736249331131878058449625684948049,3464764572890117580033120475904244556180858019959170468962629416039507,31140950614475461440596,2476177509301538271429878002774,270825064560115206143390808,252571494337839955330280902384207967321,1219710258334838891068355997659837873009760,28558900509164714061609924083758178,2971186667128732985183248462948,19472975300166533287449279930709095,2466271569954772120498770588776,1822467786679834455706182005869,301050276248127125394175086,308303831273901293109589104,2495990595001978371718526415986,31584104822205691114611,691536856232048340511687632346929394365556,3464762923366940096920902130736566476420994316181682002120303426057363,418008177944853825535941361170959076700013361813352777978999649438,28383337873165919990701497457850523816390389162913678266618636462315189442,18824057038719933631408865756591349,2466271567593102496904482960631,257528799168006098885653752,28383351381116245857448591913409122335159499762464687299501050122107532541,257527913670269359289578750,85080896432393559910628975008767980811,232516303654714725057556843933198352348964347012562656529268452090196129658202,8578361953813762322126624101423919627137806375962072949357174192385759405782221519189180802839908,232516414514076305054018401675354608912367807591133348045904506774702317811106,6302367029883915215784618871195939132673805094345407116784,85080734143383199721572292067951687153,1388518230497209830032462206716756895020530,305894981645786601554753013,305894981645786600480847351,20528264785627380275045410214000123,26505860599764758411679963727395429677608419381829452012800301643128780287]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 32570905976160151113901789060014650805760110282586155859691281066748265721602619136073479926971301585893588129058214524029708428505276427972240332795624318604463332724560368610864574610750533614770475920761182185664553456690777828470408210505845064825361512928728473411007702832374095691337156354139740287161808435551877546079604265050297535512578291854271066037409495936723099520355927482534522953588398732163054907194647755338073576862763763511598932651746865311682168164537212902742021119444051479140476579378390954106159350779619575082346389297776480870436355268794157508661201432398630995448688629655312994482999945597042067480617766223568892659763777133844204870033529455071700161794675000654061903741187733031614411329251049709857634393569104974979720476720107287987422810407153805784137284192412547455092028061978563581118951288471053655926866221180312026218608189149217953003665985093757174304021968777807996833061306239755785009380794741008374781301358661063078389050728006543103888287022578587799222834356417487026127188439877772231145494421118358363309059097034987250365315123157394038512074671456460104983904219135928042054780898244056910475066447865751432222279869837675773765650981781440111199270043329495574768626610888187628141008564710100463710153261656436701660053207418766364401876094344133967617097665074656816679254114880809121304495363536913931889799724205834575963907708704178385060443754730876581194048469015600249894482648871471573165115459434328093736776115867204595829026877419670048877598258119741147515443411998417528518250101579193873987359577146166450537672244191906565223229320793611178998766025376417786981259234752276036733759695099870621407432780436554017855723546636117449202016352461419545639683715265321170660467847601518254763651679716902200215315148389955446069016501586629447793840089232357161340810572429572867645560744354849039220172959336846317854782366036780279927358544882985924114966761712362436219784225359364619188109134003795271602283688754302226097539789396105801017606637439522195415503334038251416067171157916194961519168148635929537787942935677777968534321037542050534714227555553774006717538611150300181904951999967553618083315439236863648975715202140585414366870609395440261831671861875178884635040090797562880477974758584900520376042458874148116184213804364786416290883106074991559864844860136905917998056657957696432936547307823518303860216103952037660219374191784943431690941072264007476954265439577377994842568376168240136276151542242150057711723228850996567400174277654417781994596121318530350299368688329155079469635478745010058819044736478609046585090368115621492872325611753760952212764970897627490201286668017220365602320922181236513163109802927992311732771431046426880082844073260520224761550608121499426103529206248055716917393418645741967666329170163952196922428227612855118341832501128881582918534844101900367617300578538405409307457319486664809389471305787623645820)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51628990852482317503944244378337861553712593965096319526549386,10705599161022448156507879813536130634743723918,422945496753371339710406338075370141910497055397637928836383291280,51628990708809033447707595799238835661766972650149935171155862,51628990708809033447707595799238835661766972650149935171155864,6302367029883915215784617816510639742786943049088340244377,2080058390325826637983610346104371633108901,51629137998992638808557849368469564650508389225802022381336498,459410260233473144847775693,6302367029883915215784617572814709321200824662038864443371,6302367029883915215784617572824618889538406686946488465390,511803546317603888143643123368476546197758512468429063147537807355,186112122522223554975678289550843820030,37930991895585996650495]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1469521306772729804578770066400974986137966376389888200000140491698976041817463785711179265975222445392900229343196486849801986964860579657527318250005419149171953715380710289177075886556781612742125195285113225471873469661207993380603248316071971682287867471973377016451155076708441047603738593571968646401179460866486283996919080022095094181612325738162703573440165723545445754967306246873376567270050326832962096964983736111877328309896637967210371576492666946853936814544779809998917066771043395052748777313472969570453445644226108466779600556475055577232090904916262409833782736710972606978699946036336604925674146803555820100638196190823389740955486017266162931526220893847605110549098503958856185679583303121929397908670367439842311973166308510072811534050619127593915807529488375806201142508142581837810278558792542143880215465370529768118340749093421095393436601899715151118166385214774012728365006671781879571248165068840690987875768581824563745096199181726103946333102067543577976462178958859590506236051327172985448485722207910435116553868302097698475194974794130713382796542724987139275953805216834854581487731518276757546498811394859236161354113511367218142286108334385847008137224332193232276265177788829580913443283711845279465819219073468178590781703849284138914145005250901874905667176184742017755410731897945298777205941876087152583305904491479445649346670956231049407393513601639161147405212506498405006853828693598112930631715333451512560350628029275514534561685932444300887306134703478356356147143940857170619833384521328016025554130290223163450834768667659531704417882289117517488618117752547539344552641198792432521673109098009093277741635003522641567400530488835768723167569591966888956061894362086163821867555929662642595861890892727431216850091796452537117233611934311111845004997570362376374643000699517124173799997288744547241750892307091770798716613854913568476010509198039150002975528457194040345783390555318324600016945698793420381558984368361899221838546082035300452620737568391269512063826697916796114477964796747021399523325326115085434866428419930617136983577039537559296144524061368026647693388092326213872915559821849538255193536227508481389228639549499351057586198888621795872618366090767178287720666130535050825310019062735770097862863754800418460047603377861865614218615103499923920083298132225233330289140600922046538880756523104118092830678182302705673845655371821391836224345231845805273437618395251432044563121988797042680876777058544381232302263566757192460150978199441520651181956702704256781178910672746703838813961296718854336726404632853144186827531098872147781818427020193800953440835805061741938704698605957540259792371550706385904023234811076036018578114859786733665371866885152590586778086664310079854827227296802021747790952667247612819896560179547236180)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [769331912827626369114333199806483070859131810914482283,422944692990086112356022386814455886276765085976537040226769352814,51628990819557608618153663436720731088621742524781405743790191,6302367029884004445988667691528220542013451447964074424432,51628990708809033447707595799725613458403950930514006418307185,51628990708809033447707593140539227361873516477667203372464242,37192960029470448072819,304684728561435147316410484,290170534095339431124187253,275659882268902548737276022,34535439787401395222647,290170534095339424681736312,422944692989975359761722416316074812617203295433433748815985162361,422944691886563602003620668350153647521014780112232726695227865210,51628990708809033447707593141107362611742991759508307847329915,422944693088055073646165471686395281257872745630910159851816401020,422944691886563602003620668354142386302607641074919657324258703485,422944692990104080057151732934932282378098499959980690261452699774,51628990708809033447707597128791349966490610470929488688363647,422944692793815929799914810873616797292473399498599231296851851392,6302367029883915215784618627807023888853760006978391685250,167502525477800362327216208232658155651,640152901788657959431730719601965844537004839571409419956406859909,422944693235285394144461248151116678998792981558288154739646314630,37192960029468032153735,2169098254481609845396737538184,166172485670591416561054809473175435401,290166990302589734903625866,35421856179289668892811,37192905966481294407820,232516856239355383074847076412702620492448296417794718449685975268724105459855,35422018535405177452690,51628990819557608618153663435990485114727768125181711153543315,3464762923366940099915884494874061568372198467959407359581161442424980,51628990708809033447707593140539356107637602157215792881383574,3464762926379948932901491172306813184946490343024981397638852226496663,51628990708809033447707593140539356107637602157215792881383576,422944693161614859607817345315565982132046903444093085246479579290,3464771154907856466283115617476679817978041379290486142186625419884699,151546921036939606610116493107076184220,34978161645170424461469,2495990595001978371716375034014,290166990302589734903625887,20447115340175244891023090726123680,19797741476888418943878138688878753,270825063190952745406740642,769331912827626369114333199806483071111388368582129919,20609394410743802832889489194432775,168826885110894110680176104608479230308,422945697620492164745921459268613221632677037710091511203047061866,2466273990020272877568820820331,19797454239743702809986264134236525,25962752094399687247816815367076219,51629113479063984954336115633375637406332646204845153833630078,4314014412441722859311468335382410850474980291836406473933590048455039,28383337807337300194211099265053307914655789713543424315878515707044051328,653316938247227607768970473062424648576911463540890245581878770049,659898956476512431937590349792654050596842407003424565035273206147,646734920017942783600350596332195246556985356372002252597926738308,78947133791252781201214672403832427558225751564273180786735493,28383337807337300194211099265053307917314570263280995745545081780397291910,671417488377760874232675134070555666440537754382331725437155064200,28383337807337300194211099265053307917315543957616648181246848792284543369,28383337807337300194211099265053307919309385951294021400180604253967923594,210377886208024209373018507,30830530399284500837718460707813772,289508606498591493719099253804858138610577391310185682198328287781465199917460,232516303803047088877129478845045620891531818192153711994635067868880252615078,232516856266315336169847978946083782806117827563108821444595758976067764664803,301050276248127125393160676,301050276248127121098193385,127827493537112600205169174687875447261974418983220644944787889398282915344183110975535615]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 328450038772203537925342036269045434159077160383530984092152605251103051644254799846098069596501293698365208439874491843878565437761019213766664562059696338233246867842650848164910082250820533835814912674646148160463335849157336287478536360800892896317423777381706867639630063697257975269936279570333086122710788689047290938097382876092759377850820096202629545653616432584322788360588654897050304638413029623943809231079804586402808847847445800100378973527104649191210355175723347530353897993987613321792968744925987580883718487553359131105094024339282095891410784990126199296191685037493714420261462801566005108346113563864857517249620075268682126943730947871241637361519213567916413481327446702194142770966350331940024339660073091325582397686673056523778984391493876307626966574882343212916056567424869179040523556661657435376107503482192053087235402629058878223205627516822118966427940757579158616749184687028371515860322117069435095945758626118273516538141360543622270612490682371027079359080913243420637273775389803092001233226240946631414754799798486537445174565268142373622146108150741271285779265597579053667895504227387595362742653597289593070036531351145320987016658456860486788932244241159604792747944558241929931205438624900125148138434939626400640583613878678922139282979596196115307235611823613601574818240021543510622041535050923815335907023507189168692456086932425615977166886847705527271748652649317515652061460539347739219783510990343750895192015537272776440294619226535677609668808631992240256358417889232740075791912464336869632827357803584650916704085804111250642174903482144056160890055319706313656377172956722929042135385936031040696978597717390359682091061759214566207573713547468424821647623567002451443698951212081033100735801564003036181503039051948115868593354805692130730568639876226262994686427988185994910241528965232346958936252183502165801060090698481319311959156487670714517051719538130489728846886251775075204111038537864268934208900137045582582436955268161494354682369460645869375824062797554393751860120210182623186826197762450084732132841975621245611910569553177604731856102071632828491207248024366805231868785066805909169765783882312920322705585218191691970968085879340904667574971287142920627446014135400246040088164262808063735263756267021666404260919162602589674884906477504284209548428125009988839447361006060580452198070372681732363769776123339786021608631336558828520924962611699674024493256782138027936524886422300179072944892822221267924918101110207025889764079534984016541217001897165312057851972152450738252915125841406248079220735104050567971569697186618594369361393458070932666264657036743779394858350761864372753520916678462004232715121630702934741379851737150346287275466295125609129999066882124946611490318806540482058389208533136413146878412337774955589268519870618029405296061279388335149079001294617211545376362833827332845441925307365874207532023160452489285487816827907185160469929749646467426915073059893955122625800674150138323755599400111417202353034884386817451126429602162271882681711924711501028697822790934052717925769829122453390924550029262927559918810925645543011704)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28383405305946696309795895136468036441748542483836660554472374871241177604,12683808338071804601871704128632488718812095681868782636355996779123474457036310620943612983949863,51629113479063984954336115633375370010074495882481301510175272,162184314865784846490311425783475124780,276876334648336228391533102,232516303317707163190977325179316698436866877339555983735048235803614666209840,3169280048465509030704834198066,10304424798714567733427097402391096,1257898209957242648199701641793,422944692376977142684393041395493539707858014067832346667966708350,83085512609118574784933910580807907967,1383048447557819633495620414372115571849856,232516856225854026217722191045962998963062005695153083914178719201188629101191,20609434049005937648683081840999049,25962752021863400093065534578932362,3464771154907562227139269366815869031388681030752550489538714057751235,46824911987782092590423666885304817343262503430280413975568024106336959195,51628990807584987205138906730065948483927213723586982793099997,422944691886563602003620553987362058868166516016529772135448492767,33059411797997385595618,1742414548765372492122361965492033324858085,1742394605801750115792780062607379532888806,10304702158944044785323150825929447,270826244899602522196097770,422944693235321312008700292421234939535106155231679204334637071272,422945697620587947544325636899008036646532486243126472291157719979,232516635369987385772936926302052324072598503877389296834422760413906781256625,3464762925777347163309387544044052468097661984185316867055430088440779,23253223077388884511192148377694818661387831660224480610841501849537106863604500446174,1047161832409716680899742694433222775312417286529249843425066044002732907891230843382323231731,2371654503883984756813126308018283287267102143501593906739853364252051618734717942,48102868086126287000697297716609212252789832077299455990947457642145939316160410665686047770765914375469820460031]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1305602079699083929787070051050410443956165344250391587974514564871290846705094082166190550887446532133271161561456028337773287242028501160958589852468629229708639053082165711793969774741170361283425294773394510716202721024312352526675220528465568703393023699909360279639459525538547520343736339392186869153559752341305927838213873521083420354326120221994716412567043819138445508005984116263440368340084849814928657757730776557585075931884066350876074364527416702357194713474760430696383607380624066380585567905395617873149489150128695707431822691660136774439947766208198863591473039863938537127769368358023059569626285609767725670206186784604739454860539093050899887830362889700408820154706659254621495069983777286712045042095311889847230360057138458069456857453508832746832707042030928041898554177799388857504727635076374182527556626824276880874248845108957430906351981805914714002752237682892677503865919186774518285973963185460538938589567325671419498801577776211502655980507075240865268405214555773408373108286471121519129581142933157186335504261549543238289096215073133226805030707352319719843571430367462383504431563261564106815747941213949627524457680142409609136769951989941034297043289779157371288967986240641759252047467252651341029119524941876886307597298087282427838426345172939321007490779206202887257631882393644191843688197350811139463501222013153203590442871775984034699215887392886852560199775654871073609890254989554453461207337740368578112622512863567383573745048918521800010207784574779861921185244382889180474383744568204886416639357977274096019475665005227211086388885558010598139948687192122612019800205215850675654143008544235819201822838061071335461557981395743118598121303204090566727887542504349809779099541232169015554482581218944631655469568559514742880342909531479395637265181790181649580817852270632098605458476085588743404934292717741024299265002295767132544769166596357900912768141161324181731877409042728592301412440153618325807801480929287711003879592636468059442848891917435589087445042966883193981463873578417770110517392938373121572115809265140828418309201932812993381242455065127246882936905300485158428457278931867958774412945670170716974292432879665330611226231267318683366696754432052576039691026429041294457493715415722109689705900248530257254958882334229034896546309285967508258076376773824948122422135339792316558242152577199306011549660089460633562130692670101330368180098826405066587262874084042105014969486759503618631274453791886717226194165591625148261309099374871336773697073028799224530898504095349056316512571424123246629229822903581091042271845719058042689860780254128190097849190254635017251628068386223648322533833197899864896254238736154922968290481497209702567940331351749162800779160875884861221561533461080445928541174254765635377477661757411000055950862839063717629138855682739707857356620)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [19797771156020980372297468034071626,273839142270446966772302314674379308107,81853548197502012274909791019267972468984192711758,36749175161640532425970,2436561008569273250905637698809,51628990855475472857197933555305785955453842642614156755123517,51628990822558802810286496908818988559971920093679434779770174,51628990822558802810286496908818988559969854058343179309989183,51628990822558802810286496908818988568435728996555146090429760,36750202129710532738370,37339579102378276830531,31879811257309774593348,3464762921358267544592146561238181645812479489279232387978249466985797,3464771154907071813598588594344815060448302779162494894286631414447430,422944691886566596985895591977409901383773191819773570190620409159,302267762221753456221338952,308310325320554326405627209,422944692695736215184497923934694335630319400938667544360017378634,287759176754973586400722251,276876482852898336198147404,301053965723062451301039437,301058836402119036642311502,280504588657459513487670607,2337507670063300966395765472592,1257864355311836881521593859409,232516414514084532576829542600361602681573822651827513471473703139849668574546,30831778362528642248748757804825939,20528215268028023045654385540906325,51628990708809033447707587156660407539200830862903973400984918,28383405302655686410503793507409987853081905154693902412443781258491641175,127827189572655176142103374582711260567817848806942596524739040410056017156311814297795930,1434214584138876164671265961272975818445402925571047280166337328295249455718072276906714905947,291380788206617160766242140,3464762921157964259391432836910058327589627891371213665567578809875806,422944691886563602003620586675739446526770953071688853418763271573,109625290238385477457649492281969434623558860062105,301058541290275639657807259,213351479175094277214083173126054526386,422944691886563602003620586673744793098051685575955719286776839657,85080734004695224087031339010191212012,696981372966463275720961035451447728979440,28383337807337300194211101458688551690725289232287573740580673877518892543]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 105641009467558672412207977389393988579685741916203957831343890037404376543830151902041832901858300175238548558878670936060227082759537674415869556004314196739810806508832898604149488681360107512337756874108981153262468769135127824143870360992837943425357249081481906873708994016431323423931121563980081127812904677329650000555130423733681530024782890337626539234459827725552565746229043843995219578786478635538387888663352651156449726167768728173723379900639646129862575078124504138676615064506532209691121512446908309030765015955865741933317593192402212980107746974315528997149573590615294930895097814798987799755526738144067161924539981764742635310124840481787085316682115848930639460488353531267168946896935073752247979470974779532254700249816478954820603137025745767208944152486579071292080114856910374653796739172460712882343053426295158941208414217800281347507777143342761447717547729845131726156150532401955823367951701367754923793788127522737923832704590267051730983498621860422743689547138638051243512478094269503997805608807343678886518375260983017506906294150459367433901859030613766289671388176121733809867235928109127899622891990240025228882454363116684396199460221984515653753522382116018395390813534673111632320605200023540874732199565667085616466588115333770120966701373709561481432487396453441390195363849322221134205714995362506516662492364225572474771139348189690008640974273847761491262947355984359424342199197928958398269273307006043108246289956992743582640478578640196731259874399933360014823551117081559163585050166120201097081882803227236350808478134944085062755058339222771063784011858341797005769029411068617015687127690664957860520717815196030225741091908999633628718130218140518530957156429305713264628695888034236314076340666161547259815196426031552901522685063519505863091508881769607495104598288125935244242067331171687585733199968413844913282939618185042577647244525771685892333676224244466032507413792164897454368618148580238110855861060008587668390533866897621800499677138376276898241129697734040723190094651299973220463789556463370458989749466803788255139336621750600078930103358619583659868889446487540294689176492834163314477899881908864525816478279332089661198649297511758243385592752139362596251267519522675624383656052703547090607677166965042317930265644910840944463243440727760023469258042378217218693576488626260697314294620709474284217388436289621298806576112564217227431623185684030263114222915035134558532436067481651294252011245603039761193637939164559702659681440401482869290947972449818890439446143697553468969804519825607117215972229305411081568003139670604762320326351543895228900412803069024253131057138428895877035201236100053441832376019597603269291737344961630140342214363074133382276516615425004098974215375369203690064132483751498453227458897739785360959662343627564351984308859498442703679245942213540633205985329189249029478353567109584869057977037055177333188855871562991400064565721364528572414652630844)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [422944691886563602003620586673745280014539920835606359672322178563,1238076662218841188254977277481,51628990708809033447707591146697362438727012399408652575751735,1852155376112568410452137885242,232516745797900957831204434723456530084740303518457995031161526858114231352900,422944692401497071703845696263444504755823549460881498626059058761,33059303885329165893197,18499657307960841639601579058708047,28383337879747937974849894639171242250258635258301162670040115761902435923,51628990822558802810286496908818988559968673376650469351276118,270826244305052593585831534,298638475717465376837385846,3464771154908248845006511450157773850332028549655347903372116553023109,51628990819557608618153663436720731114009923597289664304561805,6302367049980142602908862995579804044319595749697574059785,15603904977130758806409103945904448268098050901651097101405927783344073547615623233309,51628990708809033447707595799725613483792132003022264979079062,422944692916493401320198521699588206810742992740972506858205921176,2387028900330870629520073473949,6302367049979785763759774000597484244554096639550069587967]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 460300063255459579405336372518052158587298238998772279654950671590403097927044501604417605439518937456931341656719347756257653833650826610964136683116709062410236570147346561827419530689413116839502127353162520840712939707722395391125577975719523427606388178069121723121298758777460700582122573776860293251641593536119155728789801916306069898066435636723733379069795840210803722027774439589432067484131869471687583529893638303553316440060637462317761853311622899988925428612135745702054183640086405119861836209488305030055385982574714640484751608570812942580329202932608691077535088680379667944307173468287101729014748873777358989572501104089906906501228001557142058611035768183160627622083802195012238531057723745156985840896927597196885348755296616144739374968056339016304222217822179583472003665855972390064782213538436071202567723692274273709085744729231560885878106069325309760550523509632675808988843679826139354104469675776565965821123761152455105957839839939564681715744892694853846715043342292787104049448227291649792747652081682776860082879554917808638911012649483005538873439721686782252160400556761958118415072618182138903219606902508748240781389005136789083137453833223532662602755322321304020869255124044394339404026452806286672101338215401408321857004033205453513786972763109724502475871621548097688874957447097909406287350254815603010621359484242424858598062308128440440236474716209067122020573352425115374878657729373572835744722523884633496307988183777933165663819292633297833095458158499354816355424438409871623102531189236064524710371866397887094455450034127337217400303146276901241475936523654183577951383567548192279971230580943584062263950535626767226913070364079950443630761393160458738659038579301764355340050049397962365064777189915089468098523471806422198918894035680148952071289245862859273936156878263548734431294867767744042169691827163255499431210551491947712852705445443441448663988089760812762369102560963871747369055754729140338130449846666766616609016934299917121359320400805951783622827765869037757802919732132195785097447762737786908137339945618002906075432858820235574267647737582635657990132512307560128277719500748572161917540308754053248954509009296882882947539281073212160004770846131949947078005427768749993903568730031800932897529599185459774870765373680952411369852011571255321355422114212470055461107552564863788266409014316468722033919635975950990134063058123070601139288436215311446609558327510950780036050347513700218633542990334884971584858211096006096684384206099373676245329231138891313148516261324628724538791181020498835054401236624953339995908456677527361549418236544337823509572291301055409336649319901154394496935621117909580107042542524070421857107409411045763978963707674684591806001504294088173524420385788674083928758970803200075849345846430727786886670039890973643872383653348419675574459063898870538397732321910854)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [51628990834532885903344546105906763526698926337878416723722241,51628990708809033447707593140539356107637602157215792881385476,212686865177129276496447943445840838666,213351479175094277213506707967919964173,51628990708809033447707589152855428174011869144039008152338497,1219719562930948034764309080835206035488836,91354825628434349632812491823056163709152664928328,84416120086082913803342902408424964170,2525695108216388159634749997132,51628990822559899516333870247803843003521885677772610456174759,51628990708809033447707587158688648541878401375637936725049563,6302367029883915215784617573082110417709765784125506863326,2060175245436675725923900113119,232516414514100995055275924907806698573096778425243128772353734660874864345343,3464769509403691544760229874595078009728875102915747589508464513040640,232516304045699780350669821396411554623342667893960401468247535438259372867847,167502200899823163720375942702526021896,308310325320554326405726473,28383351381115844122979441572456943008917886456145577871305678699098980619,1904774467699542316377809004694078008881370543519708668578322672905064126824235284,51628990831543750125608420883063139953300313944894350809809174,422944691886563602003620603011286900794839767061940464824378900760,51628990822559898579675345997012629289605724781834578693112090,51628990708809033447707595134624837735458375253173050190774571,3464771154907856466283115617476675830293786629494382653363374311522606,3909590726132744501,28383337887976063681993573305046727893866193039419066768631693708866011452,28383337863285459602012412128618199003979517748345827948731103005513793853,422944693161614859607817345315565332995904383447809096942508491070,51628990831538268513208415349267544887580893580728363320787264,83083889986636094340876362341111611715,32174923050122514121031,220050179884031031414604104,422944693161614859973326559119483301070043249628018019937308033353,31141382964436661780810,422944693088189780984434793224455551853956217612260737090505851212,9456506967462469570472675858800742197036499279,17526121473371511968435389931471185,28558900526093807769041019041923410,3464762923367455030390602355769920296410053763053702934217444891214166,85080734143383199721572292067683254615,1399406599271615392052491995259055976759641,51628990822562822698014493641885235505473064424998814369104218,15416493386689754228425211498807643,302263925118857541829083484,301058541308287835116978525,3464762920153064008402921579663527338741436768805846586451794993267042,6302367029883915215784617573092013938024048835123745833315,310730685878893877158527333,422944692793878787889433197917089767001685071636048274717030662503,6302367047422157898430693893711287748919330296913734844776,23042055352555132662802367977931113,20203617472906683744859754294591854,3464762923367455030390236757336790066681774191309512288311006410490263,32026826679974988857756,11329998273769535584764367175291858516746715551,31288704642870307733920,166172485690398457189837073250744975777,1786192511376412569174126001230150445338397830390325961467106344439923998997496238,3464762923366940096920902130693003021646362910896364453272102764462578,8578337504905105145138256999793306678608964121464266265256255235758881891041718290005061385765373,1904773562190313780960783599500621743601544497455863783058325397240607849487188479]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 256496989842918896914346793424036710850302186042634043497978231125872541388572013924649312681596815439994515404021323233575926259545135974651591891640702471159855854957893027002722625683928966596580419926478575507555128936907056915647480143263343146501259950603621381459627344082266903236301460214761311497039314815742229138803568070689883526569483187738321729778285126390406386834381655384062370213238560874566064566362378143874252852002015802279169865237086401105302430102806117123466885405826316305456667305825511289534080990262179019049880550918359694474684984026005620183245479948000903371666590149061652718421235564797438283592769406379956985110580402698105640796028972353936436028414716299174089038670155810397474116169120505430097791142268419131086787808785236886854055989753509777706971301786878523955599105425740043367538688948101208442734972932007302443944351262737887052379376932913850382555628459079641692416912147179135737733596959798249819641574296625223850900625959155267423779274941435441203571631028645931401024718906500769676484868917926709268483152246432769178292882294394564345496305098908538579777747493156809826212757562869330512436457138849648716784196037261691776358176950140272112324739169548421475165846771382491907308069003484136139775031310848489844789379904729977913140674540382734502295302936241823338671976662865721632122216898259085075705723950362803269597954203092490340036757119246915756048266209157113171913071224435634914770454570639367418737241742331707092069397953979726077406250222139656398573708980583701817443577503790952443410083256324801157240850228610310171639655233540707999939295309550995937067341227738042977981539670563188664926550198370682153948634030505006013101009743365072243050277267471239888125504044889265117922280988242912905013884637635135657247732740736146636268974030864985551769690899936587964972253353117065514359034299007431616341176544804088231547603474677648862050891725786716279087697088041465901879861661656734213033076325462973582629016642812933058697266149838802898523376312980821711146621562392998691350763562695058181673920996457610699337891963641037596704117729296957491236732995519821897285591184782754071539577290581007450103774812777503356567766698756590626614641370931634675346919941274511869663179315884135024918602695596051727068730269605661811789345840286128934424588231224803053560996980905283060835207568129194990358889781315150890020492040836564773189298087359693666723256158579422703642290100998659425651218996708582511014255664266283657151011256693120274404955772355083972596627479511783365838171600926047700816205394594011366291595167926321086059124158391082554463775361261564853535049231720152743953214762023838781205560168718540130831663370520491196641304843875774193760670102006152182222538947915140812855655800030986739003516019325797099726746304288259635012389998832056751632533411950574234753915364265511540202861868187136739803559855677791912676656954150568198887029921997795921941676871543516660349475745807331928873999710132636787875635063108716950716119094802706942647502435634)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [422944692793815929799914810872951615297980356487674800360372748871,232516304018746416304742602765137185590855086128321570274227732368792761582212,51628990708809033447707599786679404356859167504269398068085505,6302382016487302850871107865402266846932921860654455767921,5709671394050609829240537422749369347101999991,422944692793815930165513244003181343577553309604140321428028179323,422944692793920702296049904081371238986016594086856994291866059645,26861594224124881781631,84416120086082913803378940003683943297,422944691886563602003620564895673796886302904823567464553979495298,83085512609118574784699723400453342083,51628990771667122966094636612778997603945719022960587245011844,28383337879748540895375562798904791908137608280632816468691116354480030601,28383337887976062774666407854662539298207645587861349018950159846020662156,81853548153945869309029667692856555349177147376539,10385851615280202795499763614630812,9991888202383536475579025385237017318621234081,51628990708809033447707587156498098720590348812135731330597795,3464762925777960203433562866879442159051034191178223964190935895426003,9991594165850807879227471932604812886989915093,3464762920956753724857905093363045448610589006958287182410568424145900,422944692376977142684393041395493539707858014067832311480641700846,9991888171811049044932417869059256052414858230,38633415956453679840656754321106126073424826097986466740497362196642138566495041658537379866890565704093719643135]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 20099228066378500662277601000625692399087239838532697605891426221436872858717697469776895477428432165127234374762438869077422121190282718012596003798418756653913427192065765414743733680983674129068878405285961828918603516974464561621437712257428921583376143106077249198810697517913801654692440540566792899397797004894050668180681632883527769763011042800482179283500598810891415918810813410850537583363981268729200585240814992917161718583477100791360158805155629572821795092636542601161636354033972436163249703075411624671914286213151115074927762965423104495455074679637722888236780124026849256491302425575220744932787547872523226765059547289104421782706915200542084927124310375032266187119391969687956120285220518386156163794978085350422523130767099555712227067807793633414191824501412934939932222846856337496235718145765520225563322215297795963984459771415294832280723525326664136251952614932284015036922570984141474409057014627852946350942717463656542378679441481056036623814061574224490667482028411829334331161133727728532695408021623717342555611649024122431525522035605339765779100387236481337587614066144204961732677267922409013664922313305508475092042492129336944318953733850588945760604498214302448809865517610980870984828981870955142839807082945910721685445177684423560423728534112273946350000468068263466574630895981836541309042761411461797280986978050398413972809191152608054103178958004354920206149626521813538425988863013631607513259776961188651701448205161575806214441817182255012892929312756409204605301896394073255674881983751875609877575529373804449997156847523788225691985540215483588180288522551259923669122014639452321769587406069601364151549238596429511016053174797405346297559669706407031812641643008064964638313230241673166213466017897327346660561293469672462766633020328797721940621379375733820473238331383557788074303893568454471378530468249508496281059324745601003500886685353543274165535227153567896508445537032679414194741889947123929449123287730643436276591417014872556470920000403859743080258286469848172940329423770398307408770715838071290908038521928990087706836459730620728386712027768627435842835132329857835023115368990162150067909418754814952379120691573110253040359011679755682741670634012301196058690380376161063410772737055175102445707589417365254543145951193354035618429210601936511292127405397515425280910186514626538137626282742764196270716340274303160189147488506198650951474463446338053580394879654216071556516706992981693486413351435751404514644763473968075630574339363566213162128808817179726414021422555440775231778487868572657186531713439318468205868305841834086671560381351285845946011123353740931636396015923957449009397728654958976206973828345013160596488291740359773758103654576490620793200092654844415122769422535643662089816971925195002388828431718361714378954353359919538811114549271447914679556)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1047160340136420964822113545015579619617157370276599502403554386037644595493882653324499403884,2971255582984306988123725284461,51628990735749258727050366495573146594997636420979291849671900,6302385009642656104560284346548803040216712623238671156447,23319278725499609597257,51628990708809033447707595798995417002111548594689833622750570,289508606431097825859121673620984956783687722613464187610170283860572597175663,289508606431150483009414832521763899433399081320685434826015493555160303453605,422944692867441567006349116807466175284657733276075499693691291119,232516745797925640801396912437486466877975784790376152567238028663439018083830,1388515571878800519791148287559465268495864,2371654503884200489043613806295541401215405307461288501410093253809012496623650298,81853548153945869309029667692856555349176878941693,127827493537112600205155686486818144508751533123433629240539607773266056141578368107595263]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 16390018131401182105397052036205498604237822934280896557608914788966430687082215440311313674905364828183086342425235113665190598439424363311399431844118918866981897621722984870600125675741494483298581448100706265997071698327299014266770133173602288415153642530811453681568511607476674875430886244802170769934643604500879653999657279527282381187723973703328838259263341996262517448635283211955319146277453102915644847832324980222727778290624608355167263781527141411765540300960840219899815162596761892827841299733728877761197824679946823561956748904211714461284720577127688170657052662700105269485937445496739171575830775306427978738120464018689025657385789978228413499795038105150441048990109013591446246533592678511050568473416506089487349820835080953079787666592458605522364060805787426162974596170213818913944494845769962992615475630189878933185912331533283054610085827744120733337507896141230009827921998663824513737223491050074233133947967154453642892537277782048608124477330963227096786398816396955297049142542703166871863765781859441965595451121744289672993781105616988096867771406529465068140299760086565360446189419924568385410440675929721900127948832044110052391127984450898660118741716498598267818531813621445942986816786969609811405192593941951132963243281899390755463835938290613744973894279171035235361595996171439763142772722437820303076981910516139536970527259736774568779236589301330407909330413028954035534945973857526348469896915439989340944920620374129462937836507248350480243757780519852842575205490155996925910303709311537107719719019034288309485440215123018233417955937354405273355020567802064981205260965418712023967343737466699351149970458789174308864785045644064382510517896629411760474461101956852806222671367587913306175063599312572038000970127858572456064431215003487997941192637392284481024472989718003518592697952146372426100633014895816204642749225438774413542423187930834762422587665892253222608251674553576811305040900355521451299033947324685638528670345049385827536275846099825452057692765465164026401683043321470430940205844942767744552001872169153670061514330054728211325343297740628777761347592546417650381596621010753280924114599403362253534600198094814728655552146531507280755674316949233874275292362269078357990622253345450437883277985406464271104184759676434296921586796864354928151051846766645478141881767857023043946673647119102850536291624854831810464056513506732578148571174645246754904096929994716554920787756516093227199228712650577359139267738407937034852836765157074751020366301722867048360558735970402587694796907111289204258786350628030559344253256748052137534043841287268322500065539664567420379960900215147949298760747425592871093707378742796201172576443314737592122908948416743922366514564934025431414459339863316757966629783950376313801116076221958165734590763370662230620)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6302367029883915215784618627807023888854408571504221406983,6302385009642656104560284346677586281740814103469053888392,6302367049614410354427048271145598239517856306628016392183,11676255695807547516314311872988238951299598123297376349217264347690205051440090804279102019942955864440789326267402880565567537984489471]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 627109698358327011114327428336440421027131728204588993811770703896998689379636243307828517612703726094306719130987573397051382002332824175464198710616254459086021847379068082992706943894410401315755241420032201856530760613875039813768455043555322357183424212705081682133190353818729694957001960282499577795212721935089287164914444670515175009268684947277285975083481536382840203737292088679782744652384266289763495315938123071900673596398483638721635238425058210216033473966302852335168837387378291620358535835370000670722024887673315047238738307587188908005442290437246369794667671320510644040387727376136915775281673228316450927564079040424922933934376686977156901799383449448924779412724308582718614640477616650472413403591364170019375657699572613347483113123406457399520406188362260508244036127450557268685039905518449935382527569728848363397492152556797741172836006407867425914461401185655977225122821835175552038461885955045652869843743673167069088111283132448192647811214336607956937429175216055953153063205344223267356440157567850953453425553612724782186131300231546406232698386293899379870926248702584520305021125414517111221962901901504336125663025522162800872879200346263907752212810434757128325794727114968326391955689555197710328204498500462017274225596188752613740999984406024506058780267125656365559746437875112417821685856429727606339507116272278976293687528364817191658075558258445903354976327847113782320480665366265493572529255265044733765039786454350595815117311035656686309428978915787425320079896586637778242203329564956520834003834703157291885257967261332446162624941635027533355987151496409585783763796318556922809706961336563336131528062495150973288633926733130410568319426901708631757865874481002765170475112822642594286692181597235434782229660401426606714346402576810664933183635236316221385441719481724000176647915352119437792463047589204683596393965712514141270068339958273716820230897953571861034675925397915853081735960146656881275641219802815888169245108480424699706862685077836202584626508827719671361915278347603777048573185368803772221242219365939408064835949036802246447479963067314365846371914711255379059429141677088916807445085224271196748901975414260055449895643531209646434329804157485900201272496824697498363836096901779058484986459181752129131323855291575420390956183768044328258476094165390020715119849656888909307431568892872184999558134851880558477893209553264445148505142420262583423845981412364456484119591570808149745693124632715084572158527963391376008301560415257530311890138862888189887788500125250530265438836242368934747824246846515665023751067307484862250204791963861453350321210615858163894264315448253283025976378770653156174709182624698277637819031844600594126991308672563578727059959444706871100)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [769331912827626369114333328589724595807343749777770525,422944691886563602003620586673745361173905821346611786867352193056,310731423965038532850403361,281713662087026933195393059,34979134528229899421737,210377887072750523273988138,203116214722944002122074156,252571493902081432952363721812467435565,3464769509403176608291893709785872064617851668807844382352257712048176,51628990708809033447707588488241162880459637360352817004333108,6302367037191646437114373466285493919904844756163941550168,769331914299502778129859368951107132108449980651325689,769331912827626369114333199806483070859131811183643017,6302382016487302850871107865402265637269106382287332624779,3464772800412953225919908163757134078596384954980943891121831869860256,1904773562742372598989994663040969157903060571551786562191420290169501187992111611,45803227360018415909964964274959550310263839161866648871160319]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 45646844356559682635530476179845641997727190359126339755813824583164112654963904200651994880375241472913777310370471019596158293433156570148156747268550436823582932916815784405776101548470482017644249388611179047344828465787228967179127297251707222975488277359893817023477386798364610264117811752582398108583169281557064005673749657947525366616655220888490388105546154277278446811281989314350380112464173452011357350237728015496039460492641141672965268047895946382025217118037755300411643798766718540985616045961336481548913305836303375914590483564554528338130175165555727320587128792308915310551361963142395735091358015915353558711857180959955075987718621683655908339472222207696093584581616525806910166146531358849898251889725001498049241080025540517623901103155484871148454764760353831940204097645257643398114609880001441644446440405607983205045118618765249792276676522904812907087745861321089671170498589196764127826847327254893953557662155662275197252070782531870297744391083146532934980126233142210906772895260062138183538707768054209293864385138192430570856499119891377622417306402189905970163877865789974829429063220191959484556557352517347100081639593676057001437512416444851502843733781879079970659747802084616368625141399354746194952996585203918007260348210724811040822235902284856968384040906712636180174528005337712119367311565007183409791171853302265192990684798790096227651948346399808452795247631722966603720084153072873851767206588611186761982100859446244994405860383022854044004482444872578713976811432116027014263537141035642637535457553854858852845118182058204064106195577203898581193682303670980304435952392926222914145451967464056265560981486577911624171524901963581376637262616787456187746559186089425938840217168057674716968291992189563482049171091757965938107835960828217236957113270553749206957157410284219691846352838908788186855220349491999371487237993881460079958784522303758982096793416881344178234223540513082677438866467464780326778020073978096909443383814937624954880420915104469893884005260617629018636525523989396481372489802107970071145483160235711761852640771021964262197901205897809111705048225100369234061295861347549008128843696618288890531905540599898349136732633751838369247641219579485459681688369103306244611012757175273144150726748539290862479854623839727201768444805766474173881485154047578796303037428826645176729657857446901716269861700282342741903728702837046114098495329930533977478561552057868551296838754074375911015123663556027535831105294160781004032954094573830491005841193927177311961552982740566467297105095852800058994118837364596636569362808101798714744319931550454883723166387606199719302416678753713793591487291208923581791076692421736540383048579468819193787101268811988849566933607119035891289855268358516612136166047104273254644159553017345479971367858293659358352920614566048609432492828957574324109929809089927742085670199402848560901859238428)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93912587015091109511027001929502327985733863656367]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 432 s29 18944 (Replay.Compact.unpack 432 18944 1234513002545184271280569845961220971176943238875093558410456767980580579621754398766431663268118573202561510360047158966975339689055674058989086405487918109641687799967648095663989903591398129392117922679399157448379483968907948346857990443455841785836499537965156466665929211397221034058004617147141648885422764068259760460797572880295272654361992440615543650947971324349610713757031001631719330212798135121867657032161012152522151575262186453418923447569784797397114594902483047962455414281566914948006455116159059970949589864555447499807821509101849930325274539367860530306438219931409864219335814180822015636968218852650337261379180812087389352023929440736255579642629236041457011616891074471361282639421322015819688341273329853481233997670294094938967765882710660857581170953298972141432898999163654210984502843693334322773052816546271278844991612487752996958835019749403801831734154960688540877288511399584088844143668047566135561716614999567012922772502226833022488636056220197381107060384019684802451859033079480787764404338865840710120700280691619267977047363629550971469978498360341919121403030693520089836499126153571501049887618018919001085390161457021907903844390024187827443765480679283508031564353558708568520409443801292322158862678981709076156111295524002882285650288737064730864157093602423908488766994990805110855668364595919087585028579032057914681759016148847070674187144612453079276111752976259494658676703189208292136100287261601842335044026530663084701531113649420347347643707142319943668171249479100991176200109741809952717222301593186468113731985362958508543479331839552877470278389456501668684298853061404535939274286892123915659354053113781340506163215348780331337258871726453365605870361428005115422835108068574981463925362676413669275331519442348097174320880127462792258507737024067097407693758829455853747082404893400345358060942534828893618651969098341181680179100504485382908010541612735229851908359975000139168004799546037168510633063472762514949032493349930836604378651374567865420948871839627323185478524284518823814136803773492397444310426611488170277624956200472474828632738213974061311227545842279053191180930148679949479484548478026119591146682431579364988104406867886930865652107264593544617823801289799031625700842199254219418416385109847437776472416541313094011134928355190253278675523936238544144010565150944653671354285097484969)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804171798923630371074475710243709876494967575885358068183688689932566528 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19375
  rw [show get s30 19375 = 232488804171798923630371074475710243709876494967575885358068183688689932566528 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have bit11 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (232488804171798923630371074475710243709876494967575885358068183688689932566528 : Nat).testBit i → i=29 ∨ i=40 ∨ i=65 ∨ i=120 ∨ i=125 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=192 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804171798923630371074475710243709876494967575885358068183688689932566528 : Nat) < 2^k := lt_of_lt_of_le (show (232488804171798923630371074475710243709876494967575885358068183688689932566528 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804171798923630371074475710243709876494967575885358068183688689932566528 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=65 ∨ i.val=120 ∨ i.val=125 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=192 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
