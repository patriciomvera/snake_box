import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 22541666230281))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42333143932933)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 6346382602072256233604) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 114908697043081)))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (.fork (leaf 46730922074131) (leaf 46731190509587)))) (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46731190509573) (.fork (leaf 99516071190675) (leaf 117108257235091)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 47830836387863)))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711)))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (leaf 88520954912905) (leaf 119307817394325)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 32437539397651)) (.fork (leaf 50031738724379) (.fork (leaf 32437673615379) (leaf 50031738740763))))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 120407194820755)) (.fork (leaf 6862900449933387776138) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)))) (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 103914654638229) (.fork (leaf 8117288054694580748428) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (leaf 86441664369572064459407374) (leaf 105014166282395)) (.fork (leaf 88521357582479) (.fork (leaf 105014166282391) (leaf 105014031999119)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122608365592719) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681))))) (.fork (.fork (.fork (leaf 18144022470673) (leaf 35736342749213)) (.fork (leaf 53328528793629) (.fork (leaf 18144022437905) (leaf 35736342749209)))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 7084274890716363292816) (.fork (leaf 1335331) (leaf 23641983311875)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 23642117529603) (leaf 28040432476163)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528088969251) (leaf 55528088969221)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 95119098552483) (leaf 99517145063587)))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125905692565667) (.fork (leaf 125906229436579) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (.fork (leaf 1368103) (leaf 25841275035683))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 88858040197222780681601030)) (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 127004935774371)))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 57727112241189))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128105521160359))))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 32438747488291) (leaf 58827831894059)))))) (.fork (.fork (.fork (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (.fork (leaf 129204361732267) (leaf 129204227498147)))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 103915728511147) (leaf 95119232770189))))) (.fork (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 103915728511141) (.fork (leaf 130304812916909) (leaf 130304812884133)))) (.fork (.fork (leaf 130304812884109) (leaf 8707655931444491223180)) (.fork (leaf 1433647) (.fork (leaf 26941189349391) (leaf 61026184060971)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 105015240155307))))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 97318524477583)) (.fork (leaf 131403519221927) (.fork (leaf 131403384971431) (leaf 131403384938639)))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))))) (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 62126769446959)))) (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132504104607919)))) (.fork (.fork (leaf 132503030849681) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 132504104607913)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030800529) (leaf 132504104607889)) (.fork (leaf 7084346957107568115856) (leaf 1466419))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 103915996995733) (.fork (leaf 103916265447589) (leaf 101716973625493)))) (.fork (.fork (leaf 134702591025317) (leaf 103915996881045)) (.fork (leaf 134702859460757) (.fork (leaf 9002839869819446395028) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 101717107859607) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 101717107875993)))) (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 32439015923739) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 1548349))) (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 68723570860061) (.fork (leaf 68723839311901) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905971869)))) (.fork (.fork (leaf 139100905906333) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 35738356244511)))))) (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576082975)))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117023) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (.fork (leaf 1581121) (leaf 96716463925156082222497824)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 106115691421873)) (.fork (leaf 106115691421857) (.fork (leaf 9445602264933327044768) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))))) (.fork (.fork (.fork (leaf 15503794375) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 15503777927)))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 48933166964805) (leaf 57729259987013)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 48933166964745))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (.fork (leaf 202) (leaf 6107537483)))))) (.fork (.fork (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 51132727140427) (leaf 44535388921869)))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 114912724082885)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 123709085556937)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8265082710607389065360)))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 8043744303020015894674))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 117112149942421) (leaf 119311307415701)) (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 52232775721031) (leaf 52232641372183)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 119311441649815)))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764505)))) (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595)))))) (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605909) (.fork (leaf 51133398294557) (leaf 68725718605853))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 123709890978005) (leaf 139103322218715)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103053717709) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (leaf 52232909938719) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))))) (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195735)) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 106390194929471084095537232)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179345) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 123709890961569) (leaf 123709890896033)) (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 133606166798563) (leaf 133606435234019)))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808136231)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (.fork (leaf 57731273498665) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738633)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (.fork (leaf 128108608659625) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 9150666052579048063176)))) (.fork (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 1925227)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 131407546245323))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 138004750229707) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (leaf 68726792478821) (leaf 68727060930661)) (.fork (leaf 68727060930637) (.fork (leaf 68726792429645) (leaf 110016382146554406048989228)))))) (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 9298240007368016167116)))) (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192090855) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287)))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))))) (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856946225)))) (.fork (.fork (leaf 62129856913457) (leaf 62129722695729)) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192107185)))) (.fork (.fork (leaf 132507192074449) (leaf 132507191877809)) (.fork (leaf 132507057660081) (.fork (leaf 132506789224625) (leaf 9445818464107210014928)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419)))))) (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661))))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687)))))) (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 70926621024345) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 2056315))))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235)))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 9372081034554964132026))) (.fork (.fork (leaf 2072701) (leaf 70926889492573)) (.fork (leaf 68727329366109) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067049149) (leaf 9445872513900345131228)))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140204310388959)))) (.fork (.fork (leaf 140204310388927) (leaf 140203773386943)) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))) (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841401) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743041)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211)))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3457285) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178761) (.fork (leaf 3227913) (leaf 3178765))))) (.fork (.fork (.fork (leaf 3326221) (leaf 3211535)) (.fork (leaf 3244303) (.fork (leaf 3457297) (leaf 3358995)))) (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3408153)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3375389) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3408159))))) (.fork (.fork (.fork (leaf 3440927) (leaf 3473695)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3178789)))) (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3195179)))))) (.fork (.fork (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (.fork (leaf 3359023) (leaf 3408175)))) (.fork (.fork (leaf 3457327) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723))))) (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663))))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515)))) (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3211601) (.fork (leaf 3244369) (leaf 3391829)))))) (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3539285)) (.fork (leaf 3211609) (.fork (leaf 3227993) (leaf 3490139)))) (.fork (.fork (leaf 3539291) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3318163))))) (.fork (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3539303) (.fork (leaf 3178857) (leaf 3195245)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244397) (leaf 3309933)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))))) (.fork (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9663807495)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11543085063) (leaf 11543830572))))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 1695751) (.fork (leaf 1105999) (leaf 1695879)))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199)))))) (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659)))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776)))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201194520)))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 92369580261406))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926))))) (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 11274936360) (leaf 13892911144)))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 95669054717996) (.fork (leaf 11543371820) (leaf 13892943916))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916)))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [1, 13, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),⟨(m.upC 11 0 [10, 3, 43] (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 6] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [24, 29, 9] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 57] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 19] (by decide)),⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 28 0 [24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 15] (by decide)),⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 42, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 15] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 39, 23] (by decide)),⟨(m.upC 55 1 [51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.upC 59 0 [63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 0 [57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 30] (by decide)),⟨(m.upC 62 1 [60, 46, 30] (by decide)),(m.upC 62 1 [58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [58, 54, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 1 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),⟨(m.bitC 3 2 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 3 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),⟨(m.bitC 43 2 (by decide)),(m.bitC 44 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 50 5 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 53 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,81366276542476,46182978195469,81367350284302,151736094461967,151742536912912,310099059052561,327691245096978,362875617185811,433244361363476,327692318838805,433247582588950,332092513292314,340888606314523,464033908625437,464034445496350,393666775060511,464035519238176,94567933251617,94568470122530,112161729908771,367281180872740,376077273894949,376077810765862,499223113076775,499224186818600,55572729898,57720213547,62015180844,57720410157,62015377454,62015639599,62013018160,178140481753138,195732667797555,230917039886388,195734815412277,230919187501110,230921334984759,195732665831480,230917037920313,459649822396474,477242008440891,512426380529724,442056560644157,477244156055614,512428528144447,459649820430400,512430675628097,477242006474818,512426378563651,24430153796,28725579845,398961164933269543421546567,55572861000,58794086473,63089053770,55033827403,63089119308,63089512525,63086891086,34536232497912903700560,178141555494993,204530908565586,178141553659987,169343313154132,239718501879893,204529832726614,239714204815447,459650896138328,486040249208921,521224621297754,459650894303323,486039175204956,521223547293789,521227842523230,486039173369951,521223545458784,21745864802,25503961188,29798928486,21206896744,56109797482,59867893868,64162861166,55570829424,32174977212080062009457,208931102888050,208930563919987,477245766996084,490440443531381,477245765030006,472846644777079,490439904563320,208932176760953,204533591281786,208931637792891,490441517404284,486042933760125,486042931925118,490440978436223,481642737930368,552013629591681,34536448719079703908482,244119770468483,230925091967108,244119231500421,525629111111815,543221297156232,512434432610441,525628574109834,508035312357515,543222907768972,525628572143757,244120844341390,239722258862223,244120305373328,525630184984721,552018464051346,521231599505555,525629647851668,552019000922261,525629646016662,516831405510807,552017925083288,31947657369,33021399194,31410196635,31409672348,31408623773,33021464734,31947067551,31946543264,31945494689,33020285090,33019236515,26576785572,22281818277,66311590054,67385331879,65774129320,65773605033,65772556458,67385397419,66311000236,66310475949,66309427374,67384742063,67384217776,67383169201,60941766834,60940718259,56645750964,302267762492004626020765877,274910391472310,266113224183991,266113223659704,274909317206201,274909316681914,257312835670203,556418657849532,556418657325245,556418656276670,538822176313535,538822175264960,538817880297665,279308438048962,266113761120451,266113760596164,279307900653765,279307900129478,560817241297095,560817240772808,560817239724233,543220758712522,543216463745227,279309511921868,274910928015565,274910927491278,274910926442703,279308974526672,279308972953809,270508584964306,270504289997011,560818852565204,556420268658901,556420268134614,560818315170007,560818314645720,218839483159155665702949083,4107749085576597725,30507002302834934255472677865918686,379611858025047785011482848,25962752060549764298613802255945954,3723878398533908715133967536356,35421856273850892062953,290175846307156131593326827,35421892403824187412718,2416744297419774144179768430831,295012731564574974149791985,25962752021863400147132925538177266,218841991844292096164040951,25962752021863695240977312612389112,311907879299243541086212346,23909610725211147211003,2416152829,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,3490025739,4026896653,7248122127,11543089425,37853958419,38390829333,41612054807,45907022105,129756063437082,129756062912795,402469848453404,398071264547101,398071264022814,402469311058207,402469310533920,391706724463775440139620641,391704363136410020340699426,31289353326164871090467,33650536567599693697316,394124871286943072905269541,33945864629959086248230,191337842970919,200133935993128,186939257491753,472847183614250,481643276636459,468448598135084,481643813507373,472846644646190,508035851194671,516831944216880,503637265715505,516832481087794,508035312226611,25962752060549764262585005237047605,2357267556681259372349974155574,110874169656,86178107705,37635807919851809476925,379619974628471217820340543,93181881081063554290827707446968378520659747344706,257527913381994995692802372,3179184782133857213496648732999,111947911497,110876397898,461828554846805744978694476,473913975381508598435877197,2476177510334555939557612818766,494455678061052546466845008,2535607095586705494856107430225,2297839181240535331792960917842,295012731600610359648588116,2060145022143449308805405741397,2139382855178826834701491671382,116241895767,116243075416,3733781910583041524623104545114,291385511383846930658562396,461828554846805749273661790,295010370147117758516138336,278084965896596592349352290,33650536567599694778723,31288614639056880046437,291386101679666085457367399,102823137641,2416750342639168027681126224235,102286266732,113023684973,102284235118,297423793991242605182685552,2476152119350389037211321176433,28042366043830084112755,229723062631056051436032372,30550979072081988686201,102284431738,3773395991840173693419877044603,696981374102783336584288512231770890441084,110337495421,3119763651097492908273139454334,696979375635865440794415236090395668844927,2535609505025548435034754519424,478750269027835068952154497,484784271504135513069195651,267197991683150166724317573,696981374102783342633197795423551758406025,3819501137640591755,2535609512110016986025940717968,295004909280271238586569106,308304126367774272855937427,2525627403204806843238224007572,2198811231504886504404969623957,113022505366,102285087127,2535609513438380717716632736152,2991152092830333721278320939418,3783299521305122794240196153755,2535592580064073812629827588511,470287788290532664729211297,105505984930,470277161668759962972721571,67797605706495997883648211980384342439,309522645683378482124132776,309522645683378482929439145,302266286590364541470970283,1881890119114936044387171766700,24015571433298488652639064568369581,27009186215327559356846,302266581756288517379789231,105505788336,3723877189608053071708579172786,309522645521242299274334644,461828407236833154376339893,3763492480381354750471275680182,111948763575,2060125676083438264403349377464,10304702166201142054406405964435901,25475914766627096899847914416869823,37783526058004213338561,102286004675,111950074308,4129922732009881355041239863749,3793203041324257920268678074822,309522645737421677652578759,3525797111177821447951515521480,114095002057,2228539926482603772240298643914,3723878399419406515654096589259,308303240906033340366393805,2357267556681259363553881133518,1881880445346907620353327534543,101211345361,308304126367774272855413202,19554471362787696549711341926355411,2515715411848028972333639930327,2079960525695456527984223687128,34536232493505190302172,297430878405763610013012445,2535592586705838537843216519646,2535592586705838537842948084192,2357267557714277038278685790691,2535609513438380695724521132517,2436495720376259463441191571942,308303240906033336071000551,308303093296051949375623656,37634654943360616010217,114094805482,2535609513438380711117683921387,309522645683349892941976044,295011697718145550341771757,696981374102783336584288512231770889916911,2495908376090808459675139052018,302266581756288516842918387,309522645611314291016176116,37193104116044647141881,2535609513438380717717438042618,36602664210315653419516,23204007592449161808782309384983038,2060145021258005580073207796223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 373795510685225109805754132162676525753201636282099451640117004125819671213204150082920586598938248937100157129666764623953821766015112697345872447375190772686821724254415003766712579903477895776633599625062801320978836171154302010735415066083020089141024393266034142549836866882940002209664298559827947425678314290619095819493732561872342700035170563158369776303563482349091803244671179781620804524758507623059498155317831374437012213749933216847209063156584343059934880382088692732962649774120135508332338651816020487636861641610746980069925433227435614367495626674184169015582303889208392604143391572359307528846779813693097758455893045765627227665927523062137757264645906739653328884381507555709396344493562965755601320683623188672015698469584479689831597118272128239895782773823416730923449732279200959954244174414171965004841989932120686558686287658786148269748831064615951602132690076198712509774870434076200325543549039321417328077711041591128868575031852851718220621803489473602192588144788842092152793891472988202296423269738127638334790206236694719751587858427906453408611425673562310772747571716006428169684492502259900062378924897140008302898606967637059977029447373366782144675440603643061924285997912069564328942043411259680010983919088945369390457800258610532113317437167960115653940192526619602920549509621339820159616370691048068701992316638428555265439699797175818757503747719668639368555023969514542674231812635740194181458465979462319600888271637786854968703407896690335866969723351886966737317903288798196781340356785873502729399556686541960844913030607217070518652951024928708207778721625590266619450404887632071078584093811738276375321668804320532209805799472398049521525332387804973139827240825422969542890339650571415679472914048855488632529840543920162114850233329336835443301158636326550368823855039523302930626228718759560475523668201676311066056119767083828931273577337567545559415535880868285251465749133359998068549776876417982570169784132151967786704760460776194770606140573094158072217488117277177596495475567156720060417372879195687726599908212549761131375313602313176070743501702835078898818245258610729649950282543188516217542546948095797556139661989516998614682772864050603215527872903143779674172519759378672928238995969451155105879283262109148163072700499270209425581598794167434954607277160172913368474886236449780432644985350532657628612043587508882991286998424582695055238162041968761640091072054529582650399857173520051214931143976172335151689533857490689127231552924924845578669076895122820286126762805998412261956845060808202863542771919752559216056875872861431880945352014760645932207533795636895834314320835233144792890186185183073151732733507802401626343280056032381924085824524863852659545892964669684607232810613847555067036039518890283323943640193308932217456892203948754444779731561329574542845015580352748618050164625484472201830225554302959231722754059039615363697070864183347764777665394055419576604988410210012617518088218108204016388198195042391262796978139875341891490874487546036700037699627457488085911362306252985969438134312758202389874361682493606756061009835522833158703767116535420546477585720614690142031588815357811832511900462281615959679245399974252349300280867378173288985760996226300343903995186744804483387274302793937725896788935414553289827777163553078276303911635952307425610918659038761011758863530016610501130822685629247892403907760584757016937897982471623279725075225725518483558056467863420335601509243872259713129880068864422947596414431223652785219285527592419761006503445581823426312290940594099905908666067942541948195864269848284249345259683892129257302905835048684540216305841406692129656397601679792580628563938451336611085802626414174899528086120962991845812413130798640440623641897477920101726084478416620298357946234123655024235057193034322750123167521551816442287906359667020124647349965809781814062482845248631215905697660288229642814508618307304555916735884840207739488755939550159723607473941091221915058050101768971914423422066198568442583394502240150348687444418403544073239645057201868514949106851526483503847765403127745435228577951637661901461238970989493863163380782213562252559753434053594719097661522106845688689736956130343078329238645871064017366874942552973144034550692433707109314711574840367851289760868548091319405976539609408663637973683362897322819320270555138)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3109780340941191454815375233536,250274653576205597506572818,3773395991840173693417729036821,696981374102783336584288512231768742433302,70456386216624323759461067773664432666,111946928668,251477971261320859529810461,115170382373,2436495720376259463445487063590,461828554846790351815905832,3367340786149004507199608328745,24177890131257704209623073411109419,30992789678531565930422283925426732,287752387290192786956325421,30992789678531565876414272769593902,30992789678531565930457468298039855,30830530399284500837729454481379888,30830520495764186554687255288386097,309520579431803470082380338,479948568225676996370371124,138852469001444680599445800671694418525765157950014,297423793991242607867564608,101210690113,479958604479581744309408323,70457359891139638563532955323616924230,110873776724,5709671416650001142816093063617878126127649365,115168023126,3733781910583005487027845075543,696982703574227489305465605738508566008408,84567102042,308312981777792938081489499,30506011848043778176258150432543324,461828407164757958756635233,22716853402797709424417319644861027,114097164901,115168154214,3119720129029576518541408604776,4594210436187886188,2047375332365407694500056957029573159162477,253228318989209752806616308309103350387,696981374102783355927101626065835537732212,696978715322273227601225813210044405650037,691534197451419366315262964140858274222711,195868859424670205243167352,3723877189608053071699988222585,27585315141253940271372237661835899,23203690661661232960485980597949052,3733781919733707576651456385661,276870283918123871910335102,3723878398533908723922275439232,3723878398533908688737902826115,1350400623226967356942505512586711093482116,116242879109,22717170333583424735482398665904774,3763492480676610742045980365447,84566512265,22068380834827200363113491885986442,3773352469772257303688145932940,2436495720376259463445486867086,23041728506161468258095874416710288,30506011840789780536692826153063057,85080734083956028483959120700346536595,3367345621852282965716307153556,295011403236850093464883861,25962752021863695313052498836361878,9367738247823555503598480029703544266689314613725429207705,1742383309149212469470205187619282899341978,2436488466673677724694029636251,102821302952,696982703330828645146361929322973008728748,3783299521305122770042350047927,20446570584895658054765477626778297,5709671416650001023973849292221371735811723962,250273177998602546657006267,30911659965154702896478035426972363,3763492480381408725488492253900,2337511298759113074572677255890,37783273852023007089364,25962752021863695313052498299491096,213351479155282403686396023352931914528,25962752021863695313034906650448684,3763492480381300654490599134164,3763492480381300654491941311445,421299791304184864094456063203665001202270143858485262418566878166,2050237874164552062214156882903,14273604068550348956020416551939481689637524446,1127141491237061981417905887551240872301548,30506011840789780536712618435154925,3451287890363882400674377103213680951247069317981525195890648251536383]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3153965351080108668881508872224106435341262295394567322764931286168533485920884110709797250099550670529211859230912610302530161898517722438603107705067416401208280477937601684631774703081671030246160837287171241881878028382691553953713131643771674290669544221759540878474860920563112090090809906928126552068991889009127240082038698336730228129574258378390214885979193522680705799196508787849845677958762559431545160304853377178572583539895421022444636417051431692999706333210066697593899639492402268308018738026314398823507935603970778075712691739896013690134573140880704480162617466830396312094226584737686797722892850998816586115329300980943131824253747592637916207146561981535761399493448333156739492601580454335978125363249648856948698812533301205335017906962019665406292888546228011757812631582820289767935537112173674843530991137024806391449881724121804228302323538951789322066526284765691870447673234165595373377017976202474747539796059360161311385594090023612095331178167337941029175369353579127690428386183604083640818967127930906159791656882828576968892113636521433459962156807981590542057934922203071833213226162779308099175028343526073012286293373315383963968101323960570374214354817547575576782359933601808218154373902857314374719421530200055246973140677242342853543881259025899194455522096070288415799100113209331918901909746940358311293361615262358208320885450174431127564838550081783854447443061958239455328655390672454686357046811034545853447137685688600849761655135119922662727357917790280912895522813247021643107694924943308917531612228638589543678183009633551435250103839830185559235463184286099708614042576719420707066332406994738215028439912495568625142918614626558277429799988392553399285863976807733507761741571677018390788304652136768025861734302698255800359544014578631983461313383796719877920031018757528134139434134310494029071782107408582699927186822463872826255061641742434354317269952624949110825055180952260427839198517810262530599153049468882530324499198054709326404415473821694275611346981525173411815440947248745587077199476435701868456636658601953961891650680357038245187673041949064963072544930550678644873800112383114536461740148787135693466273216024250049225365496113852407667321656879215475960552091397188724676176860993589757474426868225996490005152917511139716334269293856813174791487758754730628998659550324499553952699169718621683498189234149730841644565450616408717288912891680029658683237919118588026541358769865776670525327239143495649993460315105861067870338768964344564643198796600903895800333372809418195345143556234484612121265238757868637984771133367531517366263438399513370003195866751859648928510416668679090505350544111061239645525281438382481747888265076801507293475609169404735600389618055799357041499567732941919576677445615427436565654420309217243856641214158133334796602584597520252522354973031004561031262768685020264030458517759740945260968916349818094282056593112153716209296790045236105971925511888240191820826868909172477525530426162825080793262355744349339803034426786370846660004134392750680965046413912211154512679486344700863871195478490899013434662220882795189319449985922)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [162184964378319173067663356096038966364,113021064288,86177518689,5575850602598093892719091464805437723013583974,3763492480381408776077034001522,67798417171261757632956485501488141501,309520579431856255230448904,257527470516024240295744777,2476177510334501825987165656332,114094019853,113020540174,110873253135,86177191184,25962752060549764298607203038303505,253900692985116129179112723,241814238730091270764696852,109799773461,2268127411667032521142139196694,461828554846790343225611543,30506011840789780320504639868671256,2416716485041508486718147040537,249922448552422044946299815446302037277,2812866950717532497528352019742,1822468994867658184605565195551,4169663750920776907672069608738,93547167085937084333789204710314768704585495123235,696967412583903376551116235834102146798885,3723878399419406482655862363430,3109852876785534289526578058536,3179184781248341435964895008041,2773151323824055724554484061482,3733781910583041515824864040235,3179184781248341394178352878892,3723985992931854458917058516269,388084079850297972158829870,28272896474683411898701809358351467309609694251602145833513463359178970417,34831632655246777521459,231611567893644918303349039722569673202279484804552085144638949376298492794167,111949288760,2416744296976998214634350712121,276877368242553078756578620,3624823851101936661010415195453,10385831803401509767735200621303118,18824344290380910050531342291866961,3773395991840173693419876521298,696981374102783355927101626065837685216595,83086648750900355681845256572353123669,287123632921345234632269049637967238488,2436545287220325404174139561305,489630011036498777707058523,84415795448678549124482310457865508189,3466348180898822679940456748383,3723878399124258614864468776290,361484464525216039005656421,70456386216624325530816945786311742822,9317956058027188911068416241286539404453251273538647954794,32470161148251430589804,2228553225847625515833628431726,99063207279,3179184780067605682467221542256,84415795448678549124518348053125010803,454574999821002989960435061,379620269776376397172643190,1747775316915505365225059051482657567085949,304682956502802060767794559,3783299521304906568672933287296,26043881735241000870702729293337991,30992789678531565930450872033056136,84415795418924466409405199440967669129,304674690433802035743036810,270824178197649944226862475,696981374102783361978372380764608531010957,116241962382,2456363213788789816722162226583,5709649632596505552877699659038353708949837209,454590495212163078945510810,2436495720376259463439580763547,19959772940113096557003625862895005,23909826915584906827167,302267467254038449236809121,295011108088938300936132002,1897363773877899189893112894343441592152161834090922484917787942789138730588214698,33649779844097590302124,35420667275173707650478,36601258895891119216048,20284846164662158320711406885868979,23909718829193849738677,696981373615926245292694270235690526578102,33059484033738884519352,23041728536384761322409794609124793,4540129834176255419,23909772878986988361148,32321614270791040505278,3783299521305050712447506159039,696981373615698460698393135481845781009857,680645826567375713745676341840716476749250,295009779797257605867541955,3724005336778040008708384888260,2436488466673677744489534002629,37191554706249824998855,34240472037204135482825,3793203037191682791817545258444,221258367996216803391903181,32026394321216353146319,37486702611429177890257,470287197922664710911759827,459410703171527897864082901,3723878398533872701722326570456,25962752021863695313052498836493785,22717170333583424789525594193958362,30506011840789780536690616122512859,33060384698677232178653,3773396000105323967916474635742,2416724952245188739340851320288,252571493743627527547370546258772760034,51428099059071858264663732892666610474377621023348341729039843,421300193038743829193928113300080630446347589130449798626049693156,421300193038794720508709275038489140970549735257014421294137906661,421300193038791725526300345496868981546233852955408544482334774758,421298987639099102052759915155431306199042385799964599748207220199,127330231016538106087867560336454715225457622020925673581536453396420325525641575781012968,51428270740487205898232204956181694410563196653952020928959977,51428099047097775171605683695578835502811664783661877657769450,421298987246732347258720135218906116148676970968608638612919981547,421298987663601069946903944244124344059039374139255786298961466860,421300193038746824176336955729414858110436167621270006971985991149,421298987246690437967894432046716308936276490121769735988670535150,421298987393833958421733843227145748228871375816979678027341272559,421298987663601064465157750657764253061301772503465279230294529522,3763492480381408751883483223540,85080409446555291025279223808734008821,188758245818256041771140290495912908279,32174472690159777060344,32174472690159508329977,30108185147923100734970,32174472685761461818875,27451601799733551109628,34535655966782998517245,33945143970446965806590,27451890065298370401791]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 16460735272934297001607977300151389046323036393257544155260525626901725054058515757734916893034945077080569784523793029570906325213750720669301148834495753021579142683332253925724501909886248497327249597806545224364071386820734939261270685947459118625201369706213490628603768411478695446362003148912344153904842535979044268846530187687770467291578622181131319830104283162152832685730002812275731875979396107679184707892584309980852498374677655504786648233239878906645076357364543472163166752143482706792170273694173692783665433150857327593691694350758801956743929623772291316894828239568716920181988562395489889013934172403355291550420405124007970012352205419911273418803724507830820567429620643493083882895945053808252212391126255491289327150010439552445357323764934049030519141710973419370815361470736024104572978651758388008686693263429243821347352709229362659582678604901604503903324010459266347532490450273737930758826510861868997806376735999927686312379491572275028358060369128151544440093041651607389563438334113154950885551207815381135999236863352567224989872906933252199290485330449805422874670088477810381457297504826730866996816739202834234254959924365283787987377698786602238364782257809843698551100332292079994300100369956336604575713707463472157204227940047519206813633546942520607563486519489316753689592533004684626079272146086194738885061183392522163201870303969361011645482944383066201949242009106967461956914107077075150217611815523448036955999727631342466231713474146544392164040100040336844511091201612974681296991586338893630965845911207345946501440270254563931876398301172984700644600778866451592166881692250325877464528022423513238027407394705017448111741785526592259293005618960269637834625580408979420079774743133568820575900007794876636200490055178891559724984753862762220285410813555096169988398317068278102876392575321831165902253619359992462090501914424314007892226908393375135869519064776108831565158375663222420133690780236632359032728875502799812713644954171000024960563223140880866440803430449940510372484575750779570157197147450370165750778074776076077391625418151460251912366343934846387061088450316388404974490756985328398465336329212721808831972716353612576003506872110661211856745008011560523703921736806148745861222856953741976641842260795987833682015187968945874188568838983027579421797741312800774567657032866993365078747971145405004820819166596482876836863527909531509413792903243144342179933831778945642478958123610673891047759304449912320267006440450460094150283457329838163886386282701554710813132782115155345131853324320413814122412184392172764463485760326101212871750429710187461232619953074637192171810998461233335843292985944099606984169786833791764597700189244360022283477052655691820751508708704216996319861096097521574343979975031463065016350660439195664378372500437982685448967684800997708685355931273424793975194293031179002156584170149182409619245656698966701427335656954870897687347642866284221123670057082629281897334986527314904033093539889898104393310126831748676802370799176366888579576650695244585128764751560496901796339451168389868637176201151933522168662371383132924044976772223660635007578674590735345901334882954557266865315683352144598166224044171576403973711200641858810167988832574457572393428251193355651153881593033519156650761976044107354636108348494709726)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [34535655962384952006144,29517817271173190391297,31583672463447323907586,29517529023204852635139,25385530408289024742917,30107896891158669956614,285340291935891636538873352,406215605132538870822868489,355432160788891122726409738,360275537912893099765470731,442483380261475680100226572,336094070185619924984600077,336094070185633119124133390,319167042423459685991585295,423142632912737698656753168,423142632894712303955416593,423138205676134613663028754,406215605402765844656952851,406213243949297436000261652,324003336069786156507731477,1238086331854510674207962863126,308303240906033340366493207,279289906697023172663088664,297423793973223807016080922,1257898213499503969488221247003,3763491271455481050856539723292,3783298311641415378067088447005,30911660032861337989466484223645215,35049271596843900279592537636476448,680645825512462633388560897749691210176033,454574852247050402700891683,493256788495342665231177252,493257378863210619048629797,4278468278593876283036271449638,4278463445251997265129083442727,4090253029095270880087980480041,4209078345839049337029869606443,115168220716,4248757717651027156438692468270,113023030831,105504937520,105507100209,475112864947218479671547443,475123491568991181428037173,106577565238,106578023991,106579531320,106580186681,484794307758040261008234043,484794898125908214825686589,489630601404366731524511295,109799249472,109798921793,109799904834,51428099059071858264663732892666610494929359956797037699044931,51428099059071858264663732892666610485257953399880004301395524,51428099059071858264663732892666610468332991925275195855509061,51428099059071858264663732892666610504600766513714071096694342,51428099059071858264663732892666610478004398482192229253158471,51428099059071858264663732892666610480422250121421487602570824,51428099059071858264663732892666610514272173070631104494343753,51428099059071858264663732892666610386125150693695286082246218,51428099059071858264663732892666610470750843564504454204921419,51428099059071858264663732892666610403050997666085220421375564,421298987491916662904125299856724873204171877708930459428377761357,421298987491916662904125299856724873362628202737459139017270269518,421298987491946599573582606098153433762512623022737559189283837519,421298987491916665827797613210034244991592001658956642140109575760,421300193038776753902367888977051310595389621562635972110667650641,421298987491916662904125299856724873065522593308967868639406986834,421298987491934626952169591341447509176358175528962079273192953427,421298987639084130428827458635613635248181229445717422568094209620,51428099059071858264663732892666610452616956270285016584328789,421299791304265689154799003486528225304736573160248297154109412950,51428099059071858264663732892666610515481098890245733669049943,421298987491916662904125299856724873144750755823232206232951199320,30255578934535570724441,34682797512225863112282,4863988760683451997,6277844106978536916317652620730071124618524257351585666656,6277844106978536916317651322517207206511654533938801448547,6277844106978536916317652620591421840218561666562883753574,309522645737428285192541800,36602663928806581245546,32470161148247404025452,3451284599355601582519041593014459699168316132900828963272109589436016,423138205676125801732085361,9817716331555491812103613364082292,4169536812676645655879899420277,2416677798529620899475105158775,295012731618629172310709881,421298987393783066011584885719652250704093991009584973433640228475,295012731564574964215748220,421298986388424084836140730526476623856379786887980846858472691328,379627943621911060346115713,24795342688717003560583,285340734711818984811042440,291385954105665107338073737,2297839182273679111708331841165,295012731618624756815861390,2416750342639167902335458449039,249922448552422044946299815446302201488,421298986952391424437063060560474179577766421086878959095734245011,454590496815459948310566549,308303093296032159240263321,388084079742198385351595674,3819512132756706974,2416735833167861145145346496159,2525695107773648276458404779684,127330231001714907867943784918803274252600937857757677138076027402045169955586993757787814,15543241090885999278304145548883623242531042697740434481894929675850642940426229552808,20446570584895658054772071475091113,26043881732822558899625518589286058,20447046011897116604632826269275820,308312981777792936201655981,3169321156518168458377012188846,3763492480381300689674971223727,270825064199759061132023473,183777976401605026627983026,37192960029468036306612,249913038346299138246847887147439756983,20446778562449478269451699938301624,167502525477800362327216208234809530043,28272896454933540242512819228209123104738537977032763627175550120140641981,25962752021863400147115333083207358,295011698492852656843921088,696981374102832883205835612903788915726020,2347406355559875410397355841221,32174472685761461917382,28272896454929923920781426183973414406150309708364024088509640572561954504,664272391165903886098524722651838063974090,3723878398533872701730917553867,279812878904908069674180437794372589262,2416739461273719753907621893841,27156778182317086840531,162184964348604984166547563524107933396,229723062631075843718977237,5709682305021128525822782831440113041165555417,35569592490168375711451,25962752021863695295038099790010076,19797899951356633096873553030190817,19798018798437139996771891847501539,51428098924368174418474208940117295213177362800292163652327140,6277844106978536916317653026516899183867879566164391532262,37635879973039207880424,2436525944407211570107343935209,1125555035717727387621891896995810424908734679542142701,2416739461273467446775104444142,295012731564508993519982319,2436488466673677744489534297842,696981374102476294813105850433238800832245,411048357058066173695497975,160190797717480926928280161294508758779,696981374102783355927101626065837685741308,295011403164785897793787645,257527913490109977001727743,2535592586705838537851002164993,1557302272904089941304692975750123599894274,2525679393951152157993381467907,3763492480676610673863373526788,443691420259010822885676805,3723878398533656513547049146118,2387020430027524740010880538375,2416730997464582686614689027848,307092543226093552830650121,2387020434898185801986774013706,2387020430027524740010880669452,279289906678997778231400206,74445774164082361413704030236035979024,36306615475246240864018,27585225980556892053241344731944723,299847992103104139846981396,2535573237251068082550569998101,2535534551181992440460926031638,2436499348039162022868653217559,122302606976214152304122268360259016473,309522645737421678457886490,307100218566825491315857181,304674986644565520563869470,19148892559436573398894741836928799,2831228796961461296053546732536721234015194157999775204918080143399865074155984679,357857391305911442713319209,4040787420632753455921579235115,2287986436843855914930518726444,83086567542033778560863185592665511729,309522645611320897482626867,3451287890364716221931757383664527869919425293350739924604599361509173,4090308651047897095822404163382,421298987467429662612910962031189908999912585209769650191401391928,4107742508908418873,2436553755900015493231129433914,3451281304730483958796715153828870603155793639458111033665442315933499,213351479155282403243602101392794982204,3451281304730483958801465524782925952930400027968305577183747937048381,295011108088942715088803648,28272896466455286461283336579816242056115451140299883211452545698366396231,421298987246732347257605081623431968305810306081028688658654205769,28272896466455286461238426461244289266993270072087835497094521686779139914,45677323562231731524274072920384882694458347558731,28272896466454281855250528865985397537145355440693824370897542276363229004,2535609509748491449034037270349,421298987001464207549917337979916223208455311098533391231777412942,28272950397866951747515976335185858164195227169371145350781746335932389199,309522645467177120492656464,309522645611320900167079761,37045314008291889780563,5397357526731373475494443725714463767805499220,295012731672674566862411605,32911838036754411624280,2337507670653596706381431478106,276877220776704463463421790,2228552016921805888008971622240,231611567893628458034687643608147774301387867200320686947449476862024912639841,309522645467177112707241826,309522645467177110828193635,299849025210844260129281892,1350402617231220314772453588674158735267685,20365995605281247586097345128961896,37045314001677369775977,291377246143254120304482155,604413935096909969432821738572785043838858,3451281308145497057976106861515415178939021282882723553822395683739532,20122596786517113258000764537804689,28272896428601851003642129509493842146365954843096099259262456425417185170,36455018197933184128916,256315592694814884812986261,3451281306940146393246455027614052208791610399245713165233082648663958,6277844128170935111151734816925534799638752728605136951192,34831632655242214119322,25962752096817538851017280992876446,2436495720228595419067758450591,3179184781248089192591434487715,231611567704880852965756057558041991597576498225314888769947853826010142119844,28272896474681804739855458497639280777102057071949691498964153984462264233,35126023839124121130924,230931840426270136929818546,28189921929233952085940,297428959638095568348846007,696982703574217583366856150860193460918200,2357267556533577324573147830222,691536856150918650112532729344155108448208,170160494612241415298551199362852591580,1897365583129253081395571707599968168745707727120406003688308406638716812329392094,34978918342278345529312,696979375635865440794415236090394057906146,628608254103506612568437919512816461300472569293975172124856489959,309522645467170511610943464,696981374102832883207163850541287111137259,696978715322273238481558189741706977777645,309522645683378491520423918,3109856503562993133419739551727,35568511494295473494000,25962752021863400093072132722431985,35420775183421598570483,290167877673881098922629109,421298987565509378689829486297027036980804690566752620622012913654,207956493658659112690784247,2535609509748473419229479868408,25962752079892577412441265270200314,231611567785791965790409003421907091842481513393594093640314984304382040774651,37192905966481298561021,28272896466452473657580998322389647841935287331593638563545206460567689215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 12491480790352559725791545956587451032679040453932865739209094196692427871392986434903624725193663708714013450581957342462366621221257399727204906567533699902762303707230177525300735738979175521105957496594317737515836600031345970862994908189779911229945377795157498427658227153494270337537927074726975558483826608916473254964321802805653956308320525025868688299358907838970698197590242341295683076736235107408138903173888373842615294410768581309559475398278085028354800808697038450994440251521917361946575021777042621738544058972007346112080893032414349304697347605917624894918128699513091429057132290022746268010345702612200842084524171128057028318007032029932030447363311775952765474822466905740278921490130236577085831410444811349289378194122164758858312468258260506730029338050417465791312197314703656585772373224520562331395359497413646566526573772887413742009509069089422018806103347910851672867109765542614723711173433545617963205109293232207596327016172405642359531475349054108243666441690061695223618298606124874611325076237820738594388369634148066934157581887474014453192140575834260867001710460287992387386979195587792672602202644008717019205877804319966949825820867111750880631507849090257040702379436810836311268050478907803371698136245733001204742367764211465304335372801294431409146049117645860695549630905475907059263193428268584910527804519851752216069141587262665765016964138114418029386339199841193250699859706717935892065701431228144990171500437492767321159798380050120167956010248010717281209122736093496614640745407359444981846709400750318373247280538774883428024060839989135627255762664298104689610831141809185832435697299970512955834256008001487793987674933480210908732181556986202629213113908108251715045034558093312934281348718165784422668446804530900250165080012639468212498367656287724214892733390145015409780856654415759958569617141574114109365197232468711826680867003930637019982999577151308902754661270199648054682709514086116600996081502367743119517039912904145229640089888805162320616217051091513315271635540647594792367165220244581831592082675428524982643241285842031059185513316195172205224777506480381842711706202841927364461907134161900942224293635399300173409853673313211160666677395937626264475483354963164472060793492559051109202037791475151525959739886874355758824533012679571118651032075872425518968985534373252930304704107433617660315354474355650823093715217775526017356925660051542867814234613901537663386210809546578899430844127323999182037579484907195192944108485791389213208747155879186395041025363168807308110388813349674800614735865751205772930984117818861224141954073372725493717863910332119878051652690926048515313638885383115859633354850327880683253355025648446767841286024634781158815736895930125161608153050070679663183191921901300115257997437742032667957521931216023117285857973005428465827173807600374915696255490229682706300424350027276657779907572204404559391661939953590130539408418339970399550486733880413507218169915593132359950334968793510938207344575387274763381182302330953654450410561462274732296371700233693683047677979674198224089209521855311851144108670203971588801288936035551337302618953090529842658187421195953014535083645044820557808788581919200568012620426273726807161987245261891987399824972849993891594154095345193849158148990691093414426800443427999151527992709405055804802074804540194162252064857156124722101684182668763299490240090021103343623224696957728085853088267470749280944591455890164227841398529598968380805432953383579813615029957530026088888757409563943372553450263971815795886830173092615031625243441804340426965708376406299370257259597052063602122904832678593870675451783746008428010251364309934335787696685091998429402055912583257298836792899960208064205275543794060958711384863371756186105814248009669140817644722819544782786754646449499119051576736485706584564448351893540037189048770440464148567756336353168138093335191620338)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [231611567853201706690906668026381257004796334336239380129113439754250110277635,309518217960358055976409092,231611567704900599020443912030547851265880805368513466882042768527318785628169,28272977357813618677443483658746837673848151994279246090656519917426087948,285340734711810198651148301,28272923437921690471448602525358908408110658923001641836107134725455255566,259947093583189105867266064,2297859734160186512993977931793,276876482852898333780482066,3836152894397205858900489783390719197829011475,309518217906306064357267477,461828554846816746537981975,30992789678531565876414268742539288,290175255524937218701301785,2357324384901914691888170342426,28272990837787153095424150347722119975558283561661843071508631198653913121,19311171596153290128352630305921061,231611567731842445137464018558751161779015226240564901662718220438950829266984,291386101481408735602808874,2535573241236033231802486790187,307098446706524521676904494,207960034568794951560599599,2436487257009826217531498338353,309522645232919560387008563,3892234614885201898028365322293,4143813095423580214,25962752060549764298607203038566455,3773395991840137655824617052216,15543241090885999170452839745459289951946439354609689524069776253581568875819757901881,3423140386208716859,304682365954746121257392189,3763488853161210035830299433023,25962742176372263129399068762052673,421298987393857905126061510071460515604855432114256740482057934914,28272896448352124713122196916502290433250214692932844214972407070378072133,17525824341162468728607610947967048,261155133526676654541412426,2386999880797222384549306308684,233349840089919731243096141,304676020545159103629891663,23203690676168195185877944975693905,74445774203715787254945616538280204370,308304569071613244523976788,696982703330798934589699265315005591984213,421300393979633971296735779222320497502455271009574721101488887894,3763492480381408725489834432599,3723877189608053051911195859033,309520579431856254428026971,309520579431796873013663837,93547479203727314449488581177599095229110697793635,309522645683396074307295332,36602664199304428951655,2357317124706043034587751716968,85080895838114635599865756829499791466,33059303711606328694892,231611567934086473764141489581891959099591504918658067366843719757522784917615,691534197289001589638953642132495634569328,270830820106540948193810546,4467867732049303669,3109856504005751019983640270966,37634781048553328580728,735094993445659480680706512620107651651726,696981374102783336583550101968689448753295,305893801954896804196718767,421300193038746824176158413652885759347487406195968984658289268912,28558900518836120726619945607927990,309522350427382521722149047,6277844106978536916317652377311435648449073126353593604299,421298986388424084836140665187609877070835635908870940524905666765,3763492480381156539303864473806,2387032521352044518912463149264,2416735833167915194939288623317,2535609513438380717724418382038,308303093242002159461767383,262368634679266714182949082,36306507388855183972572,361483874157348085188204765,297428369414349415783274719,28558890586300848794977315641628896,2535592584787124941598610725090,2535592584787088910602568505571,28272896454932736528291402829019904647556683912871450548205706552701524197,90473404646,302264220284781517201021159,2228552017807249618943145875691,2228560480287842803958927628524,302267762492004611255802094,35049241881443712377145271124760815,275659882034625200912079089,421300193038791725526434149968060165285083067265044434651370658034,26714002272539253151988,2228552016921805903403476588790,28272990841080171275063476790326416519867943869845787961162638678836549880,51428099026137283573782476853140902125205978483224828894419193,282916093842033505268504826,231611567704900599020443909036660765922623823143708074209425694491286248003836,295010370201167567222085885,3486308759976618446887509301504,270826097397764715659139330,74445774203715786664649797383481399556,257528356446190115056556293,33797732162838648166666,85080896432399606901774991719746803982,272040779520321841877621008,3723878398533872664338930374930,37783490022612004641045,3367337155682124784364033808663,22717170344465970757331703403485465,3451291181373830864343841693602892984620435261240322830993584408140059,25962752021863400147132925269547292,24015373314535170207209913720805662,297422908529501671079778591,2307771719463963998839428749600,25962128094038823589387852846209313,34978125583382422362403,1897361963853401403161073551788583513940202563185827500871129578636814126578309416,24501794604991983818438259325311274,4169522301286625155102569797931,478752777568851908727478573,2416692306082340262380816701742,3723878398533602450560311925039,307092838319823575932246320,281709381649664939238496562,256314707251099346485909812,33060384707474399074614,3644650234838800546445638768952,19797899940475415060339222150617405,3763492480380742148762907875646,2337443590648406740183667611967,243021246520722781740603713,20771713119577005320567209178241348,28189921856644709292358,8337122987065711436386981301919025555720156362678714112343,411053226980487224038824282,23123185018779166221138430469642594,34156845574283226654767691946826088,85080734133492976262689068722957359467,3723878398533818590357076351341,3723878398533872664346716019055,1017715208382050300251315152331098527013199878228744564,37634835091749663349112,37192869922289237236090,231612340943155649367696537592997701220883835180878354551546437102009660119426,92085665628290557515161652454496708536704307206553,421298986388424084836140719637441774980829285953190345794198083994,10142403264407387631154403240319390,25111398735055583297370950691739845554785293280562130534472106,2931567749578026543114636859820,37634654943364911503789,36602663981589582617007,3451281306738273703895252021224050438499618773974467576226613954517434,33507352825232333363208535753202107,3882326258719940343936451811773,37192960029470452226495,231612120087274197574874695966254714009561315164841517711812105964003766737354,2297888753102746234897924626891,33945143977044304173516,270824768637645866464057805,37488324131594596030929,2505892904176652344478271347154,307104349556640688754137557,307104349916928658944432598,3927605124642085335,51428099056083087996141411586736276687117532991999538105326041,29518339688731844581850,51652612997558112590299,35568511223815076059612,421298987663613038548072402745373095890738209009181342790644046301,290175846667452898950388190,51428098924368174418474202293247179195399041653619158397393377,421300393906053244576122103462812154789267275165278277705407568355,27451944108493899012581,51428221700626245729296524758894176501183967266974206052440550,298631686324555234859129321,309522645467177113512548842,421298986388424084836140665181627945441611441447395329808618396139,3451281307944752429040748212553273158463811827130127386188512052025836,442483380261466868974721517,276876482798848542256011758,295004614078322860752017903,421298987810729621334973982118580954321644184088383113723246451184,297430878387744801109088753,291385954105702490733386228,2535609513881102575493447621109,309522645521233511772428790,259946208121428378947197433,279289021235282238562310650,308311652477198167364377085,2387020430027686887190457424383]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 713535100787544050482889172854957598457063435804991622850003190409376660423948625390999665389103566300165794703710535270992273487920424678201075157804543260809770697166811877385168159338122482807972311723047676647904273950963128383778193803659527809384710647892646032106722743287306255759506941056077677670273213091221490306266814485071376830929044543203299589210067808866959442284432091200204079843515889277726484173281869731817779202554624979673398573628943599935104069900083071097665299410657077986956038449509938196356976028013592626409136119835555876961488117111257866353553183805830735052319669527482442196819255329688118519205917990153290521150223168143187732914761154076440907909746140577458938164288775129343476476392630171549306578218305709028706330406910596843957027110544844849582564174759424332244977496331969722274257762160427778244353347370856895843086589468823455383237547291640988057502705227693617460666711519921405888650545576010683603478165354512701228512299508697153483320975948096905046091874787869002776611166098852629957160099217817011876644807302775969716286708013365834778951067475943298415378814434944861151716960267386299902921662726749815717537080188169899939561745829290462506120282229997402990674977034949984665202975201582920570265577321550372220665831370163197774234658063042902652281815901322171429989188271693785542100474038562944708831127022750315049209963160154567977997500184555651026585817087864198090024595046198022524259940953175715464061578302725103689826068278488224183038751047946798934546278860339007801559100533928389859497284312403436932621334462000547041072721680945956493984781529350070280624127326046921090754145239825631968729880758468827377550199861224769511895274157638774224466613459281960260786576188851333323403202467568539230093639779355435489367006344746057684771214335474530153053678247853739737451405604852669204320727647284769118381825707405104348180707893564223783274777711659163828661123774170664940941990750239539237616886196305698715400147071135980945682393623237574481665649482309629998182807261009097504279955237123982731357367090126364051447356696814781964344179738439148492441457945664185812009400391629027468498589983731084222524449212291286674013592192121200126255613178838951156262963751861404922278882791821406114295896563781046069786898786911500942923040410285239325837997410352692323937846139914286717223692347291213218507063447287486282469267009587445265237266493571031588202074690154100811062187807086990980060585013320142486142537448569486715232448382614233338160714363309701199160676445476807402806155072778903812961245268560399564791998687481623036421932021545670236665651374149782209071797886298923116213611736835339442272853453423193877540852991933002680324785669836989970893213468095871757713684668519741308772228261836363371811462983220564660598017704572071081674437356308412582364981706580812645637892200595364290581112311433288429336491977916390552697138883053888609686165255711235226511389648159013817919324274511080491330502416273128267704086252937322974280859817060350030364436988516801454080102826215542756844289482486205692931643695493522228622816127369292138639538159188933835183342913874524508770832798254222617102786090560028709556520223806717189160437301836096475012131087202115544680962881968876913307477820279367555426865543076500950943499595289860161473144462589690780991690111609519002983605195666233478126286877646566835324440364409593826949677848838138903588802029118518706773764146316430999620504844649662946078932701382352291033428825617094601231767360044645598711090135272)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [291384329711228145885452800,454574999820965605759785473,305891440501511969968036354,2951402603913293970901254085123,2268178192159897108293098445316,2436495720228649453464509323781,2416735833905839001066553907718,3451291181373732748706612157350362498152648509832412368931228782336519,3367348035571725408464978876936,3783298311641415384663353432585,2268167311384726566704895465994,2990941722028486155076035451403,421298987638949426744981269113655495962859217436266466630796483084,4090256657200985375872209492495,8600633083084024112648552952437264,23041778053986333224013949181925905,231611567853201706891675810907007974852713045571803733461583302568343593982482,28272896466455286363203621964399355121181241442294176716985410675387832851,3451292826878314586843768308375597568596295448827869188204020626266644,28272896451640923478694338202972553928102444609443947539788961089405753877,9087618921352024811390322480585238,10304702164991035931339861804751383,28272990837787554854455143383636002506197490131098804619504548684520921624,84415876746671973370733302711711668761,696978714916565619247322701264044680157722,85080734143368688331677951454622816795,85080734083947566003203784101304637980,80427868191265308566993721445680716318,85080734143412215417198796830121138719,15543241089074759911384241715022002382939295675542326394661760024257221432568005433888,124232813523199499542396869181042300533244967459361,1137445807864647083870656279453923267145172274601892386,1017711554404873293105251045721857102048736365873601059,2476152119350389041610709867044,305890702577699229794441765,3179183572322485750752964516390,5709671416650406791040807536877809832194742823,28272896446707021669560862008750122597377862095072041897819629395446241834,2228535088418015971499210840620,1881890119114936044385561156141,2060143812922481788996877982310,308312981777799533271423591,2535609513881102575485661977301,3451281303725289399818495919384338229003479623672058030481571213744895,3451281305533781257612167897577587464142848327315119619584141032332036,37488324114002409986825,2080014525801965732132583763304575209904906,461847149182795861154798348,285340291935891636538710797,3773395998924552176819246734094,421298987369343961687278200447818027255174470401016864908707273487,421298987271150496937167943107651398011654867949922573168109427472,290167582453918325531876114,307104350925728376260303636,3783299521305050677263940295445,309522350535468912777796374,272038565226472660842093335,10304702164991035156725125017770776,421298987271150496937167943107651398011654867949922573168109427482,299839283726515924628970268,35420883443539787684641,1822460533715320677875035839266,296213834703536110908840740,2416740668871193653455987448613,51428246220555628550103079501502586526407168706424678525082408,1822466577016127052733388954409,51428099056078336866962019486920622135677317141027729982790442,28272896426953333363922165588303135437888091824510358426666959504107543340,2525695107773648283055474547501,51428098996204999156606113562116109647662042964226831943637807,421299992171521222625111087643540507819431184341083957452656778033,268410017024282097609382708,3783299521305050719057461844790,37340209683300512242488,1842265156787323341012868406073,2535609513438380704520614157114,285340734711847580704873275,299849025319003227543575356,23041778062448813961316353404705597,309522645611292308568742718,309518217924302857793674047,2436525943521749829174854392640,276871169560024181851691841,2535592586705766480247299545923,160191284663678515975019082395018632005,37272306354354142867972021413906551431710042626887,25962752096817538851017276697385800,270826097595949486737201994,2386996251363792715008245799755,163513705120849009428325977458597370700,275666375576769522827926350,696978715322124627647961772635966304951119,16771401888260292861150222961879115174906698582,2047307549851606683909311738355254868843353,33059411971728812841822,25680894486230087539555,3179155757435102593695609920357,3451281296493970102977664864472904479135916404601715197444837637790567,35420775183421597588329,22433835009961551174507,23319422911065019685743,35420883496316345817969,275666374730075200696228722,290175847388020042164214643,307100806844889060970699636,696967412583903371714232239643079863737208,308312981777786339131890553,291385954105731089848114044,11240904183998253720754734729834802007919172477,2832519253416520878227651763071,2535609513438380717723344640896,2535607095586705494853691022209,2535592584787088904016773520258,297422760703314519340653444,2416716484893934514337260673925,2436547711122496689609221282694,299847992103141523242326919,84415795567505076860205812265299778440,213351478877943934578174558548930468751,275666523384999464892767121,74445774203719413442108641271005518738,308308994164166416058915734,2525699947904541684425098730391,23203720390355915493850629102050212,6277844125612816613092739419822660528037243389228326689749,30830500685095895032000235791358934,1393965406985650941664802546180054111853558,696981374102783342628917574207941969845240,51428099032122863395650383679970036989473029697250262486719487]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1259016893819850597787298300868302394878819808920350133735487651030635603620166252396208014684234722878870445874404980401728176551290510917870962800992349868309365438172943127796713514510563593801572463988526513057581655645699768335755075049366765828494336607003847331222922603774034246160870393585252105331392237689762990107055241176059534378472350933533641845537203227126773367460710674987981932740946866350290414147677338830228892818850208138796145339140935082157199248707467547946660616572469629922227276642073771053495132867787527165293541859082065334745546370532017743634537469702037296327673737626836343114428505253191791749010978750049294151389817770969010786471672434515795518498652180892226514795661138023707910978310498414359039919459147210912218426536821300776151632226874182394878910392009288198964368022452051464473933791414940665963736316070138209512819355389682017107143549152409711150580203999226825415048252265510124134002011087656017120912459983926580210271347719334839961125744984272790224908082585304639214451372735691302991453433619722218937238206936921928150053436593726018078383322846359540530560590191174546778302122455247131359662524774333326836511734017943309542872707796595541365681791542092999001372719504096573613096765165475632675994692161382976766615330598754715267007168741324556682448722668549937908313008892675686656769283150154810889507361452472607484518422918096779070553240548740863641514735907102165498145800255591379074192265204035267394881109693973256148459196841645949326301109369905566275981783318554478597084898029445619540124793915607882855455091848645652642174931877838989677512653278686092445853667720948763088593673741902264207157191488730132663741979631142883631480287663481561688374781242252358697955083290239604881197239507168714951540381977274935176472590644054435635753989342016206280452780808029960930199876370505278978121972332847427398501301273020837262647363046982668026884735272970619425503209519933906732011583105001598834823500788639123196615063584572675774444784478574991891886852098274725360503689983743224997262463282828879782536499231870494557228598477877052346857842761321989562037698016065908881530966794312530235428019117896623175713256936857555693400839777390324855109784476132597178477798372145097816985104925937224995292426615340928956074512189035505051725788965140919824653219783112669235071787233920922576933889619250288900207581314413613609060352568745844563011063352737266152260265684085476924041586320784231345912843984346347993921437873409761141984584532840917879037075725922006872503177981943767258490287207043520973905985846360681744458054417960398237140316877088359561288297789680618354806752935243514103164724777706693468868430260442438208614494489284841320423293946307677049140555886626345458683373692917115148116950078222114377840072909632363741289588895061276305847432817524766014162804201559677672456081726408923345396658762960448616595865153426889737933591849501706218061890605195646096274257208075562817410208189073414036026125078628579935142921655077156638569858764597975309751602384760011188680587247651293884672667387942176584136809293506656771223953254733386707161570927861025587663429290288084092405653979948287451661762160757959855612122379116541152274400140763939089624790493532717474682720740799749697985153958214882103771925183262106516434821686023199859991589488914132340004846567496)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309522645521213707139390484,309522350535468914121022487,3763488853161210035821708483617,4278471909355921905637561998371,276871169560024183193869348,162184639830051325739460424228714716197,3451281298703583482600300643514241970392321378512429354795159524383782,421299992171542180558813420243372854891347693022312307140382858282,2387020430027470696815352224813,20284846164652564932834603175615536,1897361958110474374846823161848824803307503186245425921979177741742300891392908339,28558900518836120726630940724337717,28272896476328916406977170685920656157772727695614800328113651014404316214,308312981777777543038868535,25962752060549764298607201159257144,291385953727318742602652744,1897361961975492773906457344927264898313353167800988598657127298992569112461220939,307093872184388361979370573,24795018356958080572495,388082750513678801395588177,658863766750985332600962139141530840898647,3451291181373438401802230789143255262922368008595440555192919931133018,3723878398533872686337485446236,70511664970919684517357372668566515339206536627220456187042918,309522645737417289002294375,134471443490243762224105332146567265596027457281129,3109815400085126236027799542890,3109815400085126236027799641195,24015403058946036005546125238115437,231611567152157516460793902866616271373439379201273301145460868086529794448496,1812555803146926324958976580721,159656302076702353137956446838908638270687809853294913143150994961062830868768324771028088,3783299521305122741461758975098,9479583339375591408445740947793406073786069224807869305941194966075495234285698568247312384564359,295010370147117773816503434,2535592586705838537842411216011,309518217924302840345173132,25962128096456822802554302876916878,307088411101245885639859343,2198841455831238706829390716049,191031531319292801675959442,270822702007711306288635027,75533788104105689699129985723661763881770400655179954661432469,25962128094038823589385652212341910,41525138944568870841468879932210022970496872898058066007188253631966289053,3723878398533530359980925164702,23204007592449162097017086804532383,3109849250008075445639591140512,2080014525801965701904715870424972638723235,1109328481019049873395005070503,2060180081140026275020795026600,34831578539474889776297,2198811232685478125120501783722,3783299521305104727055732284588,2436499347153718307328715693229,421299590437007163259661476853805695663504010653510723969355783344,691534197288971879078010793005898055589041,2436495720228649482054496197810,284124281611710407660215476,231611567152157516460793890892533044478244572464565020113944733417167795657909,646734719126158342741321362882856810734755450535295903364045479094,640152700896873518572701486152627408714824507072761583910651042999,659898755584727991078561116343315614774617337460364542270834351288,671417287485976433373645900648468757459794253837247857833355943097,651671232798121960867786270457780551400001423449644899473172634810,659898755584727991078561116370567303924915102777812798789915679931,666480773814012815247180993100796705944846046240347118243310116028,640152700896873518572701486179879097865122272390209840429732371645,646734719126158342741321362910108499885053215852744159883126807742,673062792043297639415800869803774418814479224385433181177623223487,653316737355443166909941239613086212754686393997830222817439915200,5500250419085118942196907218215717189291708802714266973746855611899075,646734719126158342741321362922737464067779772918122321826116705476,231611567152157516460793902866615959152110252790294916220107488333856285793477,28272896380878603083593007914211695709660370005003677627835508544169221318,231611567152157516460793902871000999336441546348546458447282857559970252266695,79549711034926997176243441219369874974205553392464267525921992,169105443568488299338908709549278860323848094680877735081100721002513256191209840346012873,1531978384009139146395668238229373573253125055803897736459358865412562843746180592623885163725,169105443568488299338908709551287655520721834905173959872886509172336225221751068376112334,1043085767521153202561683788464782284190874320418492868966236308165471017862367521719024032975,15543189160841006078745178556035942359447452031886421926607245990019480242478345493712,290166991725762402598558930,295009779797226828402891988,1897361958110474374846824167264680315682068758680224028940653393699995695882378454,295012731564438624505470167,56377825827973983313112,3723877189607782855722345995481,290168910709783553533025499,299840317266700586930937053,218841106670827722264288479,2436495720228595412470688488672,9817805463238320359483404221979874,25962752060549764244564007510252772,37634654943360616013029,1897361958110474374846823554191630700053536435748247931650532684114988594263956712,308303093241988962637880554,2476177510334664025948669975787,2525685431496448285460955176173,30505942512520507732433790361705711,25962752079892577376419072032873712,25962752096824622490822376517246194,103082735364006970223089552766844361558316904745336364815247658898987154524142060602333810728447974654,231611567704900599020443912030547851265880805530891585955027528425287111843071,19878583880573357099700322149080326,85080895838113426231216180445368458526,383170293290880326385095103404366472040116806667377954,16771467225133197514448714647082685405922598183,33059159596418252840233,1822460534305670535827316448554,664292329748109851069134687919590429302059,2386991416988733892787251748141,411052931922660649335397678,1822468994720084232015351913776,28558900518836120564490359022722354,309522645683327902709423411,3451281306940146360319918372730664150009503693163084148937139912875316,1897361962638073908108801391157841325519783684646309211057365975730621432929885494,3109834742898240070093789535543,26043881727983313431868122499685691,15543189160841006078745183578477502342262473657407280133033002826581140963498926480708,2535609513881012426525422099781,162184315222353895374032518914072780102,1822468996195931855299094814023,2047364697973504235706489508288067883638090,28272896466450464494585192216902637030356689693323170572103291156629986636,25962682755250377395123677681917261,25962128096456822802567497016450383,3406927059013178483147046395218,28396621404742838086707712434609491,3549170796561997140,28272896380878603083593013029244364466004272250132377469343043567649463638,84415876746691316183847136778507492695,25962752021863400147132920974187865,4090442841961538353041260879194,309522645737393088470424923,483588923893469157392063836,104509320682410539122826631718275898263069758987613,516713944132080871593637575597759421960284394487379328212553375076,2129479336930903436314551295334,302264220284781517737893226,22717170333582096497840501618285931,63279463357779095919923212746372653191641563591901771119238520,5709655073123041011194576762293204539349114233,27156904261108635737467,22433835009961551109503,309522350427382523064327553,1531978384009139146395668238229373573253119072051175922666816112111633231581638728034268945800,308310915688428876219194761,25962752079892577376412467714366858,302264663042668083249225099,1897361958110474374846824118254762966166558126090360720804670018494109647447989644,3451281306738273703894886556579059172973878490292875836783649205525904,51428098924368174418474210933715959315430322397203302691282321,51428098924368174418474210933715642402780265339852928515480980,15543241089076526974168089965747752282302662364083223165169292254206846408436740955543,10385831803401509659648809564413338,3763492480381300654490329718171,1897361958110474374846824118209861616024544611679972408751691154762010525591346588,421298987393857905127131962176537602250948164655969302305053777309,3712370876431515132956010441163632931041012293153564463734016504753449454997967739628962975911528976439158999503969131939,2416677798529620899475105619366,231611567502641760250075214762341253050629644112238518560291743481568262561191,289508495989755288497109769432391265285930601313812602528798429448785187741097,2337507670653596743769121791402,83086567542025316080125883188442570155,16772076944665936863558944037448405764874739117,29856974723800339718382989396680110,231611567152157516661710422774375290482432481420168726182543423261728113073584,28272896380878603108118948092575108701468808767092295842677061426384641458,231611567152157516460794061517736043672813226097554205009652300155685117533626,31436566948994058132925,696981374102753636903678039636835883294143,1792741509553738363145053380036,11062498240358156778966792609004022008005107143,28558900509164714169729298610036169,2297839180797813474023931682250,251482546107898700054699468,696981374102545643634264981916586035649997,696981374102753636903678039636835883818446,212792345033652725940264399,252580904543996712395385896879654739411,1307904426612345676906139212504341372739495591741885460430113709111304557500046000221642989015,1206052627795621372592716928044376337303986679127293354210153739891666649291958390029283433944,696981371100481599439300342064004983594457,2535573241531181147991721811418,304676020545159097721560539,90624074787994814455689503248164587532471642136033,297428959638095574791593442,3763488853161210035821440048611,15543189210601383286717143268266789217248386377661715065704422154875083716265767771621,28272990837787554854455143383636002506197490240037528076618012875643854312,37635645818847963880937,127330231001709480776395836521990796213966165431336506581449171271822096927332378174463475,128623563455179334977647650591248592668822084558325,1897361958110474374846824020169059481567766712363194858475605767971660288464461302,304682955638128525574446584,1897361964405541117488547012366312152483012865421744898669212345248852579470712313,2228560480287986919146734951931,37193103907133142900221,169494662976505762752600245083313053183]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7083578593690121302245287591259010252312260005889811372149047037262963639715414939584940806712398749646943877253740372331006054886152447773723253904217425148756954115699194854572740101783106781698915720897489673247152302023391124855650586033651693174226257130261800044379714136510381919071327082887002319310358150871305817940615700378066663544742960898918955152187331659301381184823544214865243889861857584217450638275556797050822576643231706341785820308380093402861419911828982861252227787139607321651919602988680717517647073014752109131394368896579343279510730382283694433384308299188969823259913258824406200503087971461063583526882467808314786360156099636626080121911175155087834327213174717900022445387751615880927004893556468112177437119175794348804903654636099398111508085937840697503348246642339624319791083908522105822315408567087066732473585379870725821523843400008574335874554082584799972195154740613224847591514135597153014169002444429433206383876110373472843126748143836960582817745199152231467883013228880428698924687209671498809872751337399969122591340245384619280573778998120618982789496453101389176607179080725083999794936246459584950708184052753285418934929419212553003368181315182690390680951015417989519982720988816573936879980026854333055151500278263300649338266827122680289563281338997340904836264601703921302925469646216123758665096752264877509791444364786869783967647970574800199128146311720464183494178861313993340086294606909009093763932010924439718437850037128250933166625222349433631473414334971504441281706828468439760081007012343370255946202207762668469553634240673199997614676808673336294818552288899066357382855832071316150865052165966259319028531307505375418323914023610712058149831149076642113779848779806175563225716454473409755667541609035327210503593765074394243802595185466799411238696020065530140386950780758571112211552231773320303036264631701338526195124673975736260584103442075151143632721924684433677167321338875383160218755267227997490390457087248133555215935827920372258798444125980633756128751479774745742908852892270840410178260236979612902543113821390420902589742102329104328706687194281480687305383378188125704680547015022367595016408204118913032352214529890518182646650132088401911186114971744661326853919160248742787993339022793795962675343799022348807981808747657575274396760758670779272155398823323445350519746199327217970010208759287229639367880120083340297205753401002771874749167586066334529245329451297331651978322819896549138231215838915455698047471036011732193845919897516199187759621902803347222878335290039996782603832667568849311117366013972374224598081241106187917181948644252516355840217133324602012209309973763168670191458265635161957800586439401969184731725690171061188953888458484748434884292724307444576732180724534796317863545488449896049168378726232366908366174975739418616086744180858602682537875300491518609092749993373322278062589488106990464770329062053334952720868292761802903188524246605999675800264478826527949216421448542500184447465220410138974474613672174768694732354502137949170028648587226164938258205087724491837109521023817568611649985856047980359661903253162720939740478717835936542202342181801761354288014933483409308257377281747527706872422884588537499341306704826145634736597395629323225472409904472874135199791473825061326836068751207995114370140559514798346199921594626230168209522384209493235625281495982948621742178405253561914077223243905959248246308574065069836006937595379810724306964971406936893838207121635317762823408206920405051565782180029452557131233722233033393015127952969456547658446976151030877943437414045915584636657310)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15543241089075201164793491543494138440906405792110976815212139976464280574243111869956,257528208872217734170189317,1897368297006169260700596826107474827261349012446447623227297830081310373738094100,231612340943155651577138256759680024666042729778777420211696493218669871930975,1279385922943662871698380972855090943810087572451351435229388584338679489660624325610190347874,19489294687101761947200953306250747113855474813632760622653037054429163979698420489849,383169562540034442997635304044225006188547660059254422,3763492480381408787072150281881,1897368297006331097727750495909827498387567742977440697668046614177958179625672490,15543241089075864352521556782082447460657162423537942089526278700295793622486478659499,1897361958110474374846824191826524472323771688790973491807005039044540310736805828,231611567152157516460794088455037249190791788892268512022876408515628402384839,1499385808387787369015373107214821111901394337575078290341579382192829789676477072712822628298,22717170333583424789534391629160395,24831634140718210162064219320779927539763959613964982023897965197751862168181509660643,3763492480381246578311063052261,8544958630910089652437905901076760883327572450786822533315152562204052489564235760964584566726651,8544958619469226856662735738611784420001448599774521874933918883744842654761272659806345534578687]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11830914359008087922331009063964589769171497193656356472912670477658688903910196492250662404472102305425004037558772946660735258180695766421337094612493321129885747579440984798299496553372516684340787941793796977890662573617358902566826376796903216341544390159768841172097023318083079416657891879348115404965249739688940987884916228475752913322366512789488213925988115825762008918367424059018082082488657207716725938252765696322962755564711427286928203431517288472693540529515604520335158653535416924694625793492122830882681537913938275823302320290156108569107131992973588926490543159376520365114416157878939428481192950806236860084023432943033508694307850947751910050983282309631400790849665880091603553028448372549566717628179833187133413576574122770078499444055608642411430683047950896253309142018503932219649988138150425466895825311147961610434536353257782633879269189351677873603086737966098986099343342868569881784735264675216269909545810978166654919447310150808901534123155169659515594667224063690119791195690775776429953412505782203933697320356176734046024278252512130618864078050515639351970843693429559901335432270885304986530187369740872994983539040387198281828130833938932575464437060096714861699697951796473112361062292752374943311676785459969781197635679761519019732222169377668367773407463981778028675011165422880420700438319571158259718209736545052429898489762070941384601524864148064472510039291433471778663333972050364333568921775486673127958969017854212227086613608609281220869840076353222663753646526862961027479025076041246088688338600565990592671741912052774448110111625754195080164226119869734422541260728103550985393109690056022561864251540034661638142191639550075598067269259159872889103352384759718856857049979672407129017520086031423736940357108626047210014184616198018113495191363095200411289093327517701126079801082388433952681409028515290769599177796527974566234004378843353040553146692666205509473432701729728141487356489172072937464550365515726990952937872699991946423767154021245562873424819090025714317252507340944611408042773787337725323719218837928767483072376622492743846988433746195092882585293510744796359614182426007109076105887714101420932667325147945932706625682193305751057556846026101050283294210749981860457032523527021600332137827517844187668058967283026260252574415482993203790427670047132575035462499804382837887117396673833055488465829444975343611935828117225137474611444634819860162394274622260989671450951487154788869967091787696283299946968978854465341960331377020568796551112493507483831945725303894311341131422008988907410076366866558031672639731297060636737940805423828402884562430883080409362404746344218825530541070801874856367180586255593027901186011709308567430650805562999766759257689839111058143595498592217347641295133429)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [189005658092564534446102932820021287411850858041117742618941435755192319610891253334614152,18256159462457225882046128684441749,838174121826035175363868207939849356167443772526993568,79750578290459370960686186476206813080407087152625369229697186,28272990842725675685250140746925219775561610484003578189025425834927628453,11062411080211254139453978545289241812091937124,14273696614717812060149832026570727584656007526,3451292826878363662617478620405197511107267133895396296598403255542192,6253300230889381125387617690090333166198511299377603977660,15543189160841006078745183779442888472891832762582946090281837929238542953644424372685,3773396000105017661556276896206,5709671416650406830660932685166198241970921936,38483200968867065382387825121349189481453739807074644009453370704943775952417919437692938566131039066131991929343]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9266123795540306757347177105134438431451250253112148193592161851433329383552190899684714034427333434322162281753505269266376604011736648746756006084400836763811555770540885122561004153846813282096699608781437447771140299331965372717921488455129516420398923025785664101563547997246751338517428065620015482244571533161562442923421291815027344726417135185235185530184119064911441165655196796162816740275221047048383151900020868301464603020729893180705102480025803753010347820039383627614674559895427733090762041025963311854639494450779968472564652402912714375894314183458122688620365124688317508314706019874946479525097999245646829097631301158211756002434056655898486184724442524048114899328851146387266355019839379836565491175388680666832351109779219286795908766761398038841036530796877276457192589120909151656456848366338756655813356921916088541963447005191005210057113381035315816308633390783233511528428500890012020384899702856176397285665161546213814765884698972671070176227217945414756830826983277318041592802834118470917165952476118776657176427844764124674956315643103407873128518566113830265711759378141142632110133234727400799326032136443672350379010692772665915681682093899389436160843170927271109031402424433794145110780125967704563300640795585069532143050418034832289881133498024038198716632736290174337327431668153781094171092186821367211237650846508722757025926886827564744166504490700521384621565752116344399264453987936322556387869062866712814647085858626614050427479162788031114671555074176961321891668705686675912071608937939580400379131342169137231821797984688299591444669689933134836558716842568423161259494378121997706230827702317428684170036475556365613515127213627004164767576995714714690755292641786443745153477821984888063389055893306276800312294394278030232899815386903876957753507743032198224566504772064238315667465081210104838094083409834972848157174882062255250225997094112530795096502061573389348770017060150350934083005731486052723266522780941105785084892076957370406682670251611637997770665296359219546067808429539067305167168533270880954918114846870878288671800750966065277547892803183928039971938307387572169241393748622287077915734015835357252806723789876739433777834867073903310222464059278524757473868159543636253498952872103391115481219892864497706079159828807223979948462022817844381014595872320877980884097563750627764840252857354389500220895578219751533504910550459103724588869618507306137399734127261124828527688038555790604202627790817359253258024763764078921018850546267689346912040168608330851132993401437994302668172538006766252859026450039465384840492002179510117466798768714109014703165801026486445370524553229907376517243785090687070678904157883512352148157600799214982395976626119305238680086715072404)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15543189193411286144684859751031100950546723675871037718334583581701110308492431761935,696967412583883564673603673563082477543952,421300393906050251784360183154931336805086312971932550941293585026,355559865055517164383230496202792548998369690496372398390478348671963198562953,231611567165642426910692217349467174647679522067163327995740959898594005918351,3451292826878363629694231370072754212182310797333618431725909524259472,231611567152157516460793902868808969909680565834694438791009245178350751621778,1339504276001264583296413718627334721577620,85080734143402544896157597950016791189,28272896382524710316246608563791849588607444650621776521381419787555349144,1897361962859469031277659028991246222677508079155896241400746912615583453534921370,28272896458226558299459710199926879537994333394851480135594743429692564129,307093872184388356607845026,15416453767772203485967539201745574,1897361958110474374846824118218841082441133935939518023674717731978307084105228967,421300193038642050218521699455092359686753653202486105442708529833,11240915093636298879457312922622779525890450093,231612230515197638441709869949324540538414364489009305669374809604116334945080,14273859950253934110628017565677083509511856956,231611567165642426910716743271374671073509977637136531295224002084885761008445,10304702164991035156720726702826373,30506011848044368562140501685609354,3451281306739426149522179980225267566732933245431217342368234637009872,92816594896458453414060880001395034121991429563354,10304672454430092307594128318243803,1897367392379946370270694319189138449309274060505994354696760633172615697275986923,127329805983600133015174073695131664260537925647623766749298405004718895660347526355002367]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2208247599632607777066159733811783298159523095280135213240580780224237975111846503549523986881069390001771760875615446156458677093789636823486319112174190138827337197799882623666086481957375090909192680133221720112330805312434565274652286202746943145700320590454064612510085389995840720359654873740901531084706555595379254988943422107868657667386307612274938256948818283319236523496798203415705582358996863587146727271457070809515215010713611174329939734240641821941504795333988769632276453094928695762338600378151854204599900748090604212821553240369534317781558877382931160937355337542692196943085158883488531228703914423273461306002777289175555193428902134690270442728288108503606455351930127776123247288554955448433301684942906717358350748812201959320129777181787930572753673785052172095133949853371233859802358230139230924767918904367152525897439168184942408212907374032834279877455685840399100137104931992022201865061408185057379375344428587227497719717581310565771319836503824163823963364098429425630417233400155900184343312845751228808883188667364232057184639775651458824222890532613232359513097095815902767105000309548318579639536732925510347350260333056344195371990667602639501256603044067849948718170928814411176400017280093617474243254198931113473020591134066040424975966817674403686139078966286263801331404920607783915220863846263759675759176505019035876537186287044641121957466863209665681356242683138665927875123103197189820406441192564492415621858672510726540231985959062148706583784903369423755128869575912708318075717948974546562302541722953746506906020189849276614944634736063292383979927865903084037650249205609794167433794928839891151236306426022221879554895580172153990103036036367721753324921104480757663257458385778078995857445990410415323317931991207024541982999006585338577233881518011322894165202398387376840694069279108727386771582467333725426043468626358955732520500232721092496844732693398746257065637421884012569385810131631636170267486066104470281423463473189314546164560250742045629111286805953632725854872409452330243023931616423887022962309919021157837349609545901601503067691441992222054809035273972179002840549866148431662041716924589080970667270174950921262442928482266938754799639666190506771102300556722404819061096405636342206936545666372657601715611936677204707556172875196703034401599353528923455810063643864910976861232040551462794428986522436126488001800340812042904372880291512978981906058724288961226531126599349833329572014422258892696694120429470372616218691160553147082049813869534355630081120899498921620686484202495782720214007292815589746585435141994226495357467669523090689621849694377290630278562448547104503721085194477971330655357476789925692220909728205625804493544695024372943037562013821356934759287176929845428400595464258078164325812982183757314721310490925982899941234134521271327092698006308)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [421298987638949426744981269113654684200912901647079569919879062537,159158978840338702737680827275886722846056545810253754949614839649304231378105956989576228,31436548934595548849246,15543189160841006078745183779491940310129978858137127959750026663649569278180937606316,51428099077037366472515165511150174831246645110328773154088122,15543218856995393463301114019179478704520913429925705457243028690836606304993955194046,573443560673068399084197637338313743438789306177832890030968214090519350830069214805614082064539727078598,1897361963852767780233691611425861357989201072889393631669613144626831246901552330,1897361964405608451527198062055902835236662295469192795291838229121800474110895308,28272896476328916406857429855480659389738661229231623190697866355251520721,1897361963300628072490245592120724700175460783853013230886227936754118086299133139,8544983081310656223035798622106775585934996126411950402169572586553341564983164561884877492757736,5709671392055145262606748402170314427034281194,15543189207886401241721107501402125906594042311160163613431098863198971977875275556076,30992789678531565876379096182629613,231611567704900599020443912030547851260436287660037728295842138199988504536303,231611567704880852965756057558041991597576498144185250355341172130221136979185,1043085770981962035020058809496519547039599492825047595709118517349073311342215185786735600893,279288873571240062810694910,6228816243121226863909629223116287410403103902066188363013,37486918606071883736327,4107749086650344717,2228535091960331296396007843086,90622557814575812032806228061316207341249177232657,291384330431837069465756946,210377887775312065143252265,307089590593983898610050346,57422600641819804323362251184822006874912476275793539744169933530885503409752076007417861070979254401226900710704,307091953200501355758265649,252573928226992393678359785033706677554,252573928385564779422494095605389600053,36306507388855989282102,1137515963823851781248321581241380608136926538708723001,696982703574168036743981425088602657793339,1339503611224888571765492506825836255487293,760338927074702569566618675317442737097308050165605696,6228804262460127389220654355719426152755216738549081482575,8544983081310109721385549306527945587400701933793162023656894733347170188388134909939436424701350,760343313274590976756856756046672696885301252562265519,1897367392380418174274485778179565113035322613162460932129753108878624322543855024,1043088755042678685886901705841807042852466867711216177030427046005467131397168276214460392881,2069081633325426739111019915499439328765363,252573441607734288093055238079165408694,127329805894660952972549237216507084474497638334671180723744414924479456342071037339149773,15543233678380827867226785882388380662041687393116562882621418538334765956377281996252,760352082819839769190676304659425575966581120731882975,3723878399124258614872790279648,1897367392380472151761082261033737873784385668105049180007497380167818108835112429,252573441568002940736182464284453676526,11330128950173152588693075001113294735406802420,19960089891453502785036124590614005,11062171531397884156425748300996637610949223931,1043088755042389666117956962322329373376710817788334839054396235688763139690278912056858945023]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 44976356035531048135596414275790664510688193316137914343692092710867892306060381098580787952557664817803989664129275616487107466530140733888836344419070847003461308144040309351722058528480656061935587421206383973301987347810413835236422436594024629844351814116697903335482132506179929257472296516118516569662149377149980155365526918713428881330529082466886220431421204872645227761556944525644433264094671954483138667745164095507231960799169433265009983199755055311979925578806024075952540039972331264183176803514621381130949088556419195081187994465207423849835413789720508216260214137505352530406555219361088982274106785880406116801494314274706758354173094173601655127611858177746625723189718638554975190702963557844157842751577116871978533188756982982148907533446542202194480387275672195142001130164472058655026876477013647357999935119022837348195177028489261099722750997042597812239444812967166365789766588882507757129470401605428004134412783090135507472445566138482053025033657507470573001994132823409923792913921468660438817631162440345993092777561659832000904152968259088227281978412941202694421955548271284177370339340761015958193735711481689790122716526568123027107129779911505194601420474790697614373394827533128812748388142746602982543264533362463609407217663789601393986174106961067537509878042203051722588273758103648322530855699403285327859742222961000209679607176297651949812136267059193049996906506140991723564690685592741182966984428179277401138643048825403189350927725158452038746322930809801593290263822949585082079206496484954521989174978336814821940654221631211791558700233947832276044939646731972697862709056104670491010942475010222524118949455140896028325927512543898511818526255556944041934795225075113925534790715399518410644040400395377273917779474951899045073503036083567034588364247621114751142988216688823175265657200235468564410210690652153125887112078873513573263381785395134940534884202269396120942370662294889132300467485400615639785346876048408909484086702806961157734738205110732167709421911523745757395500489462181654982353306671725594169078330673062020615525295860510313475928518857291896161390825622614830571914745968396418759155245135979952935956416023068064871167884100246943213933720249983875154472505382166984597147046999190575435630777309158553379446362214988897565731153583997602891778745323820482453867518412186832994207909827928545555290515953494499338266877374201879884553645596304863236751389864090124038406997969281346201136969897271616256637656815306157050815162412865237140766961468077622399689536899660399546867390224994286542155694758712773273573778025825317762467679296106034498104118318809181063678786661032552160443294622566886784274500796996987544595435324728323374674124209165610815489337077900972151400683226549976054311615322663846291393076077097389153063760183979019008722573516700550021014379114163580381408181137847622919943814819016622701411731435014962033548276879869331102683639550058316592)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [252573441568105699873661650736127026690,16771543448384361954585081760516164900261471747,28272896466454884555087869905839496431827256501066420565259534142853260987,127330170293307503348100003076687613725976883971643046001592092572515796652949800404035265,252573928583635181723568270829062891206,1742414550712543359723908406505595391977213,249913362488538367544040993772942075647,1742414544708890647563799339470754106058517,272039745962226158515562264,1742361375102122964107212503187255177684762,16771489008522971760387644430918588708094224155,3783299521305122723869572933476,19489294687097455217035699077015250556728432158045800892253013238875791924856214464406,231612230515207511469053794191691054092510342646132131507203261911721086724093,9367738260251136822913880779299459928069194663986856732671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4212216115862547416334044980949900748036805674487296742777944653389081603920670279670413895391119687774250236865497690324676243696240617282701087921178747676525193960958354432528558785711899629078384742632594858291764082695696761434403099445009081291950516332340237403850786676847974664161907585051230545040475706737265879111825490043624051430462673380806425399624209485930502494243677404163519063469627541376975309356056901779388778761005787340521111758134775067104910963677429394645603046395718853481028385687448182228217845447477140036182806339556852740161905730702008567574755462890025623476755464949440224895929978590327970256489252809550506227214987163443639804447571005814120320989087558002637393025684068057563706834304823609840648215685547740575024391368135139584110821307249734937538327705869644420557162842089960385871346103013225483186961737475222437788395306269612100483278384616808902333846481352559212812470687286321089214539756896440685347260090632692242973851152676079337709882208154494357131467781974516581498855675700178437013252489502884322237730014793741662303398425807685295158191217770070267928304581529321399713074718478493976803799552590970325002822654594176147718850456552905410168995614600030756593294123725348469196455736632980016644595822780131144164319175411513289996206708857765977606803513791613250250880406406940589990090042873801193987949997710736513945652742018150205764684607016792436388487766207769666851526495938554862397005370615169171692462272699197095394185664227201452746526898340498961821829115776241819594469796662389538630235972447753177071809497455529731850147041838659830305459251659131661932219223982434768225440580758787317195264990077385509988977444672360476361099837864647807225893743666164034516155399452761351072964997250314867746546688302185251291579141802936370269977158437120425961402653549801330997662692339492753827685952986996327605822031492961946282899294322129530046030490393094619588827498838148793756980414848624284669028258819440621797897739424562824586565439051475751092476731771540618363465002759468829985701182331591422920177177777097240398247594123628156159868432953752042406703043722177111615651542080992796539813468685413797117800285161791409508948407858976239216876629027977871315971052565157549632962059803054441257640258077945951639405047384500972406132952090743268302446282712588429696616425176850899790463586074167339919244558172961404000838391007985660956670913742579342610072716165991516926841235961657208157186275213887455605626221516811925493485173947194317973092746804491530323998466445674800880481679232805766737789236730629978838639117379191011332858856657506137642777763919597270642545008560897732052033615280990388006139632918821729342483619667634461974741640945226397695562498811054196180530551142400996775282409526003818491853800855800908592)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [139218781199998666204364634943507388860629688002564,12750704599036941193441681476937743558009904782848596712164077934943217092884363607832887810762765,1897361964405460231065924729452383755576780430935393610165631955235468995302696982,256317954652655673729919103,287123632921345231827787419304745281667,187009080131168852872970160344767659731441961636331773969262482849559544002642155083311248,2379064292859101857788691051966520330221098424262301063418735717738309505298376862,28272896458217919953022086502831250784851750338112880657859096669989021984,12549966921802867887273314207575028312089379762817849494858839297293632756958204655258489481013538,3486222926243858164775181658406,1897361958110474374846824020127147998578696177108558567754640351754053147858970919,28272990837787754838972289938720179999027152441395509882869699375237343546,249905167870109046894199469206602000714,696981373615767788967370575634326090688900,76533563285883895321944695128009082426757829631265377486055828,28272896458224950380534485743972207683807672217627586462740963751042656694,1307904426612345676906139212504342377296503509022238555103362804914122688191357845652680649146,14136475200579683564557762962677941619094102513156805390927357859388926399,1043085767521153202561683788448324828014415492020457243878263530736389628768862888850094238147,2525695107773648283061917297092,231612230515207511469053794191691054092511007260407421666594717159369338694090,127329806028064295282303492737782947038766320096095739353125393288512732582513432383465952,1897361964405541110899296899826288114161184726566434479993239014719124742471592424,257528356446190115055905257,70000301145162144691881922246278096505828778587504714481106804136882491388541228172084505549397043711]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 44833185962105585824368254419303233227429669418911980127428674593452520211802441819084847700876416868492749718082754749341642756970922628453015954713260546284079105910434574572383910853107842143101808578945855098779827367767776782175596311796762840862327660185694815779194428099428090486003870590893329073085851468344972950536343368749734425089179341950487609041865896430699689030153213789769420237076539960463386696826996955402751029787021701245788019762367571403976184077782749200811163321797318640364621561747199420758403199330773838576560354844242260895691841096948134781547279336577985073770072091924363781319037721584962473983973627534258606666446692970124691759379267007118818533271479386187677277202046901532621229920389086511135754412108541570351454036762649640689320102444471745886929953271858213668205156783793863090525178625668109691188389868502527422834188001190877358620121922653977058817758240936802506460701987769532007155850281672071158468186505680397070573270417746911058881208409457039534687300937000898297657541443124736670614345297840631732087676752678248761480782425454875400432694972560166643297693766834709575506390783493240102398968527322251429830914092323197585145127908394645550845870067637818090499785300095278458574173725267820886402409536824298668267048743585774723857579706926316037564660243894750288830771802437641141217540848960290060397396834797308701968072150769961135864117904102340267250171314458226627135429506475347279665012256346583051892026444031146355590607424224436888042920926381721375315606646798572300013609594462290225217706333471402211066686208317705302619047810451750780366747137715343015900019394140219212627663713069525171166797211144010591441516019146666869366476495791751402395289027546846293913347617012132660916459724446811325134258219422822379654985991242130035462831745703247122563209721222687540177357763500865335690907676715357172531438406751265736023063248658061391974230230902636242902678678116124083659958564586900590696319206160110933463358573071899275394199009869877178021093467053844022141637002449068077439228179802315765700949251773797034889558485791640358026834172975779015372476065107415122823026536343787578166868747638983276209757913851797017417399507762096219381968617480139986077497225427148041082693350310663211282806013435259966822779427531166850066071913047323019545244107159951511883647687965981918103396766110297430231469089338091003115673137793368969421058708756790183601037903999580090385715614813264645811966421056315062712525739509872953727702692085554775288956648733710873562648541117008539964217169688484809741464722437569837685086168818925898106104651159390489314911174504226166139848726254904080527667489205471639073186290981783027405275848077028400616774983241313053092375174057828533405705101387451468644968470277800815251691278284961641077971875683738204613730275706152)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [257528208872217734170651151,421298987810729606719823788003477099357555988364484073623022119589,3451281305934804681765391418802642917342219891986987178821494237997736,297423793973223808626895529,20122586822542685709995935856863914,81850871814052290831624681433315358944043824065196,1043088755042738003098932405216784266698203801111066255032120770978339604637638378658829478635,20609364653030325800170671498341150,70456386216624327449404436841426692921,72450228210301701258760147431847209786,28272896466454884555087869905839496431827256590198103393806913935590206267,297422760919513692418059136,307103758684228824688602026,28272977357815426752375681767558490972744651533093010762717744579979684820,291385805829104797376523225,231612230515215746022267912621142969900766603191548970591353669511886937172963,15543189182552464603396243590755662426712047841537443417178640792664520642411453393892,5709682305686148389784761010693343476439624678,127330170293302979004744987869845765876809180213102429919445017525243706594530637351136236,127329805605609521797080545521597975023581231920530353872463136286087553696931010514430958,1897361958110474374846824191832512244933563925889090239320983339167747021661449210,231612230515207511469053794191691098693994757694817622375709682723745155525627,25317242071897763696217637823961842186669519846875060958583854733318697983431869901823]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 487647482348174750858357360585454749396246530633582878846928850169422453072625774520976304632362829887056065324255218892699730193750529992570975051355682721036626824899746113037995659911060340566516275899215104768818190838308012736687136688176731193615073530162977273601818130890271172359017069175204460251323332975974202291201964399249230054948943667043282689303498816790731736429907844173791394110162963129808848415372164504081804096842162716657870509829608715905308197923087705880708413387856997097155607226921908125832038762521009930726286622647504779298528513591012814671736727152106277234191939958821549630133253503560813273557824571597036329683780907248216670654030453794031618437304127471390973400360083372302829388707366673765344924720014376703814132985316136144429587940390491347002812710295567921504325435941415973643244777491434138100013242582116927881247740364978845641585190771715036528091172262499723447927642066671672134384845904885788920259402316259644058267038422393484784039718261193250316752519112901020498999352037524005996569398809401443616430163133849440945640398755275609720650172351052149269302744930082976566102505118049097831199770371397331766961603927690123813330654206328175692656628842849272617298235807335072145103799687701255780872786928505740284343184734778876695830749610987204184360199778207024174561011187278462918340534236769612790244719906246004575797228742247385083763747575319571544219000615094780917803856424276463321684288243383254747019871995248988413075738224970866270483241998242378111106979236529559558156432985794590520256727998273128945764695687985819373525572002259368787749983537060213898761842243242729852027260981146989513498568023744370768593609371897614004780519980639500118810519070501120292821411664809928710526948238811537658914817838165730737351023298540038530052877495459142405816774093255309691907797740691217595710456973408848438724388889494366922698777089898464689052187332431025619537553424424259243180731261332101735767234127872179286706898479471932245757064963233103109305463280929153508020193722123603510400941694386182203172575729081254293004727539010828787773938959289915111007711318594835275828830542735544277005224492036229907331022846642670266160842874675266524382593025177598076859958900105802487594086094601396410946417265388405216375484798146142423557790978915172183159203568376699425255367405687305718453605114162821374939810913871623546936058868425811179150024790175186771837305977978393794930901949014371679448351214696830330237331544556694897098791825775270258279006654917000773128296937334955031250795054935153745275898914679928794738503874664154144294352601598276154934066069688997433963338605682902763767715063853662004570080773225652668539785747286694667862203760438047975382836376181987012894485972458256116462911501193633902215627020323632997356353353011155328947301054474394048660260732970113)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [15543241089075974807500400053469549887661649604128038749359072832696093766799370136909,231612340943149060118074393147784895126401997156019513702865658662353971883390,2525653999425228377071870553496,51428099065047572281440964621263579906769282483917969681198489,9817716331555491848132410383052279,421298987540869712129564382178056996745803915223875086980278562296,20446778552776890976761374972980730,8544974933166811593488907958642873744806237776999024769988620391307958240764207023580771162959359]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 46109094378976800215061291302594434220329127352719792182845677977879735878305038622327607489285693726670411033860833431569505998409044457275077994456671654309980021876399669235652988681082878149472860032650093854733013849750533108896903710088284055060105882427615690268027548734395874508356614266191526742151044279404298937297476697558303518050992950776165100134000850295004447878881289379844583515962491644617048360614396338625227134001462163388442534427527290907550637015932624330885062085419061081300928369214825674892338776476914183947662356416608511493147706420241094219291555864964374197218646466823603925122967347301286014743743864387831980970242837404563106345710522675093355613577982588041010015168243659829808309577966184587101725671438531798566212353817440164683827690039963441063880667282197497376931734062239541455926968793113180532200062546647481019107036126542647499906752724875917448275996225352778789276960533432503719676025856177830849252739660572821839250005180964755768576672110353101706955770524048163119433900380748300560027086464745459562480561083366313269379565987645209921675132095496355319766616662184679890741086874979801942633170218099239269168043858265141562196377744593423524484193446861571775431080584020015934124235852605427772792316300166143913524343155814893235728221784286588668878912102817728718595330967604350082074092403687273394759663419608632565803977107278455604034775838564938162806960755618156845421747922466843503777134302210196668420226184097057226011645099504037441497730018921616723920049266102361863889075446558073651903369649917549059072133279942070360157692467526795237891335354198435048038435748240286741688095639197520435091232115709096363653832820333415201265458086257967779470999114738942215513114821871619996989572577129385767220178705831434611342601517956321932113546213613085335489459921346643292537600766519975813897953696997297182051458567087114898736198747434122604953126467928668742698653288030730758885821911440645489273742229067141759303059353324389635654297788733230544959157358565163717817306494392118154557788372631666741634335841658354232647588169691794835928214310358448537839740696882391205088457729095033207295098687203905895000294592225893172858762215696903777505249986280526669338497314491492899792241640811115825605129005552366277979464801780656788177252458508054361676136384543727425000725377924241966785838224769092973656432859680229425446453898313302659923207650553694434143233249057308040578668939751830159105938847953694830428220451997786239779187723382690042481220556048623798051327407920990174474359860667738962660122960631060297680395103827853749188836073337586809139918125485064349652773890341415214162431816789045799037251589273982613473964573798798370960566531303076423259062397519315510240703065752200)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277844124151314975761836501619089335233501929840709643917,2942329484083536565492593118266354463548803279443785975653780165245344666395815568,37783526016212301491858,3451281308145619678586079826046128262605121667394538417975131712171668,2535592584787088897419703758485,15543189197933641311367830172845132625814052759209582491447130590517438911371000327834,2387027685648892163385697054364,459410260377588336681725597,18256347675284002096995674394078880,309522645521220304209161894,696967412583883564672570601847360093466279,168829156453515643348520820358786231977,35126762546024131374763,31731696813386354175660,37340155633507915411117,309522645737428272843042478,33208012896797813878447,34831578539479455084208,276877220524476501689413297,272037974534283957713120946,499298908349729660140629683,259946208121448173377924788,461828407164722774384029365,259946060457416992473525943,295004613916182279050866360,459410260233429169751371449,285340291827831633759874746,425564321925098646422990523,309513494891216874286919356,28272896466455286485770328102020755896232906270966716352572435514205843133,3451281305131948666832804911805165330485905169481827516400131573198526,3169280050826692272139925958335,3723877190198438989235613904576,28272896448349713496796393744878172802438537371116353386056411247031529153,1881891329073755308344841187010,10304672454427731124352693495115459,80427462483646074331505243783383101124,10385831759876785952599403114966725,10142413177599551355144972179091142,3783299521305104720459468746439,231611567152157516460793842999124121497497947539724843991598845427526964227784,231611567152157516460793890892533044440128959441924796344059165541380443647689,1372160081785537544056032369779075236114123,253908023169185266345754480522927451852,249922448483093774197918239283424669389,83086648671663730686843616574586760910,83086648671663730686843616574586236623,421298987271150496937167943107651398090979745415253866221522562768,658865096222756314784053004264524372422354,12583341719239132107310736421733930854286363710426275342522155535653454102076246694037936478039763,37635591797640520969940,421298986388424084836140741420165799334651762205850812122861055702,85079029856433517054833878403169955543,80427705902219889085887857352437051096,249914336579042636073343527835762699994,1897361958110474374846824167306595818424877683934279421601068650434670256492293851,1897361958110474374846824191826524471788553804026238536410147800500959842310237916,942937483754442571400451850088375141269907346016480990,302264220266747311642554079,309519988901836724865347299,308311063262366074879848165,1301324851839812090456060963316238021832422,3451292826878388185539287827880620421140848084707762557982112264138475,28272990837787756015937845885998042489985827826838640932046814041900592878,2535573241088459290209806167792,25962752096817538833002877651037937,3723985993964926137242087632626,3451281296493970102977662812613766154552026889183429208970562462723838,421298986658152280590812399764313398586648041736257667512369328016,3451291181372555675390129761925230900560545112233416098904261104938905,28272977357814421263652392605212620152334727453312563912691986075336224712,1043088755042775068327511941177840341770609056161734156379821612431924497958674845681687900159]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 358006762556091402631093259670192155890362535538865089645188936867802804729560629483628412327264050767766194266054695319081984938381251672663470172372510521556482457301438556974598372833094641091639593004908615073645987514230797695339171716974901945535409851338020858275129831417879254307115082076279262475286485165025817794692718834904448367966424934149841436255654416930847181446151504635852260680533474862936516509266006522656572049138137455503730537025881389097233416304797509821210341707574378355733811610287997940954387935935345954057275082563964681951169350847190383461965473440378315673064073013683825494046441672872371543504959902840263263175127314016861183936127570564807874064438358697746260327849561489779929322646812794583262527376490485325122405104202913269217095322758078535937603563482727902324503160427086485797109211214152809645732103991912201633608883336452254696871671372396021224108275235124304106755067837341148989091151026208350649020184702488877842540964979177774492155989862859944256250321353724676338889682537874163343940220556582207138077397722868306510530284165747770264985139446116549273839991462523398785053271184012233685840187971638864092482458900987516638714056794635541053454299159516108979351796712737657076787443458266409583777646260344145107984746942884207018265766148685927715174137287903282208286068617231166575256909043376035589352833548755470345302696531348698748697893380456704796616832641392886702583117968350808034583598468028972920403100469646736203278816107253374386049124684484523325331177865796770651550593316232927597258947848747522512762982141846391628533952812962706557128971274117921761832661337370669487904801092486529948504373571125207077565148866864511463441852999972174454733024475014616062838278408940240427618868470812241666229566321487689571186559351552281810280484302998588928279737988709155549136197615942666277325445620352701719006446568733645299930256943569718271967794079827602638734026375853219986190287441087918146523613791427428553493131966531471416715189732631581091608699365808859888979700565327227161717152539733924548611709582285763457796244708924716017639840467822074697207538499320988970048803266047521050314093121689584128361867648809364926698866512693430755170571206794503547521543050427392836407684067362428988494698148638586628682693832517923977556653839513440289304092195731535298910320170260967560810107271172630284913914287177862260442205712449730386370696635929848503668199829580228673720399210454202724051806860259838730457673967875263311878836397248028997995271963002360665825267730215324080036858391759882076160417856061997243181830154158440918271161068385632905248924532371214511436389356726724447685887005200159058397112337569546572263387350252220782261113652741108458184303687012103857324619503760125170820289814588289673537699410290237924446545139441188572833192865746112850117229283954659766011422080818060452059304439906834379927621906405715523343491448528417088485095808665426495058619568578668056715039288335325609637751713196336048999852072644252236761497467163417150171008940181162517727152)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [76734430544409790058003468433990717315016251138179983305027594,2169089789344289188200529375243,4468072241212076105,29856974733472189105285962174607673,286550102550648480237826369,2476177510334555939558418133314,308312391463996776758849859,421298987663613038548072402745373095890766014303032479261662294341,6277844106978536916317652539610314469661372540436628812103,257527913382008192785133900,421299791304286630645582049164139228006905545518434343327464599963,231612009659247074854143167223204882633252012294242565671635727945940792553912,1897365583129023841208932284882923986286714399568331828891169423308209025461301726,1043089252608882143114901631423201468825060390457564616865484932163522204849251507148484817384,315254382410355436454426270806825218342123068548145187826478688401619948418981642087609962592347074758303698857538032,4697656369363597554176870940679642047953334368044695018458111469878159625271269931375022253544616230023770623]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 67215640142774903721055699532101682948654335721844345293309681788088637395902358926863174337061745303309790911184475715545079503376197236240314222041641685615933289691530897562517630363437279898779939216521887025944589853796473530156711253609610124006746082098572162688538235447860139338102642385401916470858500321613233137597800712252795891626839735651024978307291917319798788509389055699584790542465537700800565125408913710142202155321294063830754550605479709547790022691104228494852120232662874469318922492087490470178952783493057126187824322472117503155102076059470087899750510349696220299069429354363410468549739619604851985584742010313763279099286490505286702370802336572176706003312964868278275392756325368491608896471777614293675648821065330291554325769665405036309463624692220681133106318180191633930975865710391903604623721053223890918390537604160695505874487061191988494853890279323157618493818005840401401802768681191156540892063796340775706588246742966872891803380716108196702761308018068557302807158069784603840143454469570345368354922356158236712354196685383222008935318808014873671729179680534548603507231252279300678782758873518054895544941115964790375058573078614308123768819151420667265464267715834221922100935653013059222262229073406489017070967008457652222761187377220275703064559138770325934348108335541359234908056159557208920811809007181095888810232294483273822520787152339433152293629504175652561856408828714848215847676650941229746600525697024776451668475801065656756706054883478671668465248664781406401518909851425927474602714992022321111009053791831657712999234725414236861447324531578940858755930918190237362085833999926326395046455941293737479301423004633278142308920934450597616730707224768586771872954223247894375004958222206217109926958458899819254253694438692415374427852940341935571490049197729871973818213927526311990145054957583716338054173844587459672084396071559295769381049983933150154529444277840757941231078617501861777986174711524003227323198506622725412607364005814583152002490732564062722841307754845456334226623411254161270035758549130537093315084627932341927845652672420026239568208989750118827077295122895894952601548228025142209237281615874865574023825485302983507824857117549458382737431712199806773915107630958113561213538175863147361105669965580097812703589337660112051688497582553738692111080691509593338826488453970470687095881599764277237386254395884009020715004761229938945302039253343238639822805197243916419805348198456337257669103645776265582270021732920560689780617173765114775365916860595010005561775655000506394515386633875156731693509516888777898296560745856895085971346255712869087347729956000710885927124489785155183527005775363205527679912231500470303173110867986542595230494849188798882387025761728776657647635733904480208823051914660472197206433153953490779019485917549216125291876)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3109852884902137712962876289577,696978714916565619242009948898823781757484,3451287890364618118271899140748079523860515374339407331257980826858030,766338391965153432167682194776640860989587143256879733,249913362983719222503246424401524437624,3723878398533872721526152508026,295011107998866309462504059,295005056854223827994555015,299846662081871844285002376,3451287890364618010507710402929259897456915818525410989078352533304044,11240904170041116346383686081107762873885307629,290167877674017455007478514,229721881895267356502242035,252573928226992393530623672071119352566,37488107697127641101047,1822459324789465032247671534331,231611567853162205139641897634752729670603564272031109736884199703863324750589,19797731541939723078021076520547071,257528356446190116398084864,76738991535514013483660504173482779030890542286363689079386885,51428099044095484808665140385814483953043370342595139566744327,3451292826877137525505388090964140567235995768153716508335823842620171,18824027328157957710566546867761933,19797929612346304102956218670297872,2080014525801965701908995551081076813116180,309522645683363088960828182,28272896448349713496796393744878172802438537262175212077303717797559186199,91545842460,231611567853121066923058058035383555754396939579482517045477513309941245326110,2387028896198043255503705387808,28272896471386777299293278335047741372863682620673165601062693034850693931,231612230515187765414365942713071610772334303460982419562405737829712001938221,20447154954256502023191889649480495,31879811257300914451248,2297888753102746234881818407729,28272990841080171299574424881325626831938945517580472938013397830113080114,2505862679259589916954194654004,19797929608717460338546900405564216,37192959791947214533434,23041778053986332737620790573937467,3723878398533872699523302994748,304682957223349409549300542,28272896446707021669539908825017303404104556241387224606383792736699331391,28272990837787755721743600466306230386552821088583399770900059353647067979,297423793973223811311678285,691534195747538459761721837817687379456848,421298987491937621204050486442374730192298724304996981689375699793,231612340943145777345473624518433186554341464887809696374641903253744666981206,276877220794718876200481623,297423793991242609478185816,51428098924368174418474210934769783001298868778834713715323738,51428270755453347549277253649026751529368342594563551196525466,11419293828650995014308597899972223746239148959,26616342531964040643427943517027168734579120457100456743581286827266192296,421300393905897582592306142200354957403654337133486472575815955416,421300393906053240555386947148534924862949458108967364769036022747,15543189212408977601330938389014167307869231286769330305775242736709018491058847134704,1897365583129239520782269490001282053738266364644981887691303982797178550348592121,1897355631141859886309357554264361047657467345983063694597623415626812732553868287]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 47952864685250305664714155106131677500164332708606172038876252702535677219177009948336395002774295765289899192235826794461278180260864460962447266747460063174260712179150130832263974929023773738793262618739624326950720665678213034274954412647025372560262670598356549228789971895826828957465049806032014494111746449729128099130349698511095922624695290908873905090734751502297515616996893477081368013932864912523555353701202210603233203909601139458657908608193366116710091386969355496394277237603966061440552805266206546787982963903128280034658946264254303200907229783969837589785762409943877314759343245432358085976500027303230929961150972915617075208169913884665764773416746948240094154168454302647931888984090848368122841683800684155566978443753471005313190922453460526055160254094499441577650605063761793083796186833988458574670175565060354357653826946214726757539973564589247710100188339401399686813011055290535476251977619594410579273374992513978564219062436299829575078329821519376675133499651401552259460421931391145851266819378233845042352426115751720291485619789613811621282927570189208113094327178063560999135801374926177607229227915363168950474980623875338112466502423641915474786634745320381360798279015708989937676375103823082387219013246875002600709980782660335356736847299239749473501512876854841369112049923165322596385081829272644103511804108048075716554872121282504671845580157547670006955519237394960716876077278482129648758479368707320888273651846871128735716617921508458994104851385407716481204445125863707699711779763108388903441995109531698511650166896924667974895839654137348638102331713424034583955415047354650725159332562098361810530354214621969657073015926389690084297777475923378794209643845823125945178321226700656615188641044262086719177604552951347064625001342400488513159002676492864640404122565762140890745450812656380237119792425425956164533741997790375474502701727455940948609138426721346408047352339461732632384888477790831291233702596489530873679851277267134216192888375508601272802754732062946756838251372692957798675516956722468573146517764558030773912710876413077019244352064474696278745485143400341967516542505664836807498501573802471383363605922755970300126173112034133950746781324931072559325824566942490561413287316717433272572067288447392262835520481256592324758017033748066508766810835042496416415394980689508455005100190137349818613375190408013258491964357777058615832638597622739146506520563392908709666626578714843664771170146936564372890235034165656133062505663299564383875798427701010131203543355923089662912019233401313518085734708076360150074238186245195061117143700502774063512719686771008367553892429068605320095015836143234381766013109369126122334328119917074403050523413016475240247147423250615072398324479934979510845875846085608808499387755629950903041455503283747978440915011008232100073603724944519223920337304469789291933575538569456500944549287334576590792707298972822750778143737184802712820271877370142637163619345836810853667348332874480303716029794093724)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451281301314857804521159841269930370933627121232972221667337506305151,6277865080623292663578780624275728410679941850835100546311,207956492793932798521292040,5709671396707443228045703959955864164760171789,2822658050523853139839573472527,93547479339941957464342724913614840803995840787735,30506011840789042324550737940231448,1897361963853428363108544563781340586184485087484646482709688841030285267538195746,34677824927572286438175191116899462151654469458590723417693752010872894762,114733454310287781233566183637665365503833002554681,51428270740478801773184822349111796676537793253281295150003692,150905619834227628459107383247393370240317332993517,45802025751792520316608856943398469184177436391202198502946303]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 243193254708335186224427996579592013725099575742776093746785536719509781137669149277559130605265689362613573705414936803548363391602582399699910860925742262264532380868155754913819620412135225473535877890821201285993868107954585758312548194462087425231631882228117840921462409899272523901351759635049002245859823452344382435342012028282752938724289279246210874230684308535270897957289924256904596930050518777662688629036815953564538051211252078985499578504036805513793309732955156402539155979105369134378900585229277345619618368890340764936446591895006811497368752886295763451974602046143734187804106449976641556002296384030702139770181607978735052943488429546751661515920272450222764484244488177350667702302979045081137784401938480133350212778436604055310787199483987783081222545054314896491502234883827036335683112030833055481428870624158598511391794860141338883013746382042156627768560757129885490098068724444173331887763137622664659476299076181559204428030412245133891573068920426387240345215128486328129711789498074726496351404068917380666746367849289820578757527680450905477434783839692894220994427062027448691257330156328985709633869443479877450421134446021422393336090927202762608066557730540044465607099253026388353603190875230551109918193981131580307199443770881390014724552627302005398385718023757949130030492481664429244052685852766129876077628479186359171708840641248148797765644822054320597300944814315417809150952541761287143352154854488558581328574908514019925864949599133941265211015794329681788537974636010138250240763269559869527787883286633331044351352897313212211562024779666558671893566234475834006591110914150005064339589892570898069655991608951780978290704446995673695806441744777492070430594964383787404034370653501292893147708200527207667613372169821907472776428619169808979475002648316457902950154449412096080682772594447695628747333694068937837931412573584161892013893768123306762895647921772916582264337458752983866512440862069942523389752335594509713988582714250558496389916207971656166633532678921197717180902627695710630620349972288816192257339652592335377841222521338764840881102978653685482805086107812250651513728000267624254400472768316351330860076669767408375029389590754391796921388297930819566725097108295861888514748018121145091075610152409648052587239139466476415450466490560833794337578665157169513936223079217695508882367646710266931338361700907521626258824564943299486272155266875435960377149523282409932428147383493021408199547263685706538186485370645636098262990731401831583538588279224836227514212665753011756224300787102941516329169269281315096749422855257380875653954866143232278432567833525372790026087145558330888358182989717094112331690500478435731742878775024433158213385790081145483361323953211243917152631396945158049660441303355333422876376)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [309522645683385077314598475,23319422840687685449295,45677323300862303829518271360778134339103409092290,3451292826878388149625808227569149086794835998461914858647681464448745,31731822944967077967748,6277865080623292663578780624275671591166419963263889356733,6277865080623292663578780624275710276792647631397479954368,309522645467177119419152321,379619974628471217819826114,748378731548183192853810400969371241906999812984551366,3451292827682028856148826004964805131784099789828988886975943147435991,15543241092695250632200579297741244861245166014100277511239811080931709721016571574271]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 866159902507048178419954907088480881483980205059804150114193043022950552157215328766724915209872907542174724327568095207117030129516813916010979858755986896358285393116813421383888255304241931506107044674792414144772810229295734175014044127026944185064550294912642483329492931046254474844778212216029448731022457476461818854563950620417245146908044450406492862842478951732566961219949069433884232709941367993402856711608741291306361598961424168090188325544355294322513360511707900773816296467690945746623407720077915837871296176465595673289181363511637796047900210527123334671579515541112604591345143503947830052557136729329489564745567216763219782685200747381367893067505124076697112374314454767223979549754010658225698524734760361548476202591076958091441922284028073800965780441112071541730061011438956208286258124146314770740186504732892540323292214365190139784450822212346217212349613394688157615970476611874259488645408153390248011860787378484845755838644202505413649274376206066155559563498799678387412286888254560593725936694415173446255786025315937558773717208668978198865908657819410812938425284719141225150804606406924522876296227371539370607395528363329249447736233719475532032782416289446398394736543212704573548189469852294970355251753035167848702007903831619814939155357985339183175300836777372620212015642698978837662065497865615306970317252300006799223872887783923852295270815788966940903523872937438644661795224759181647230652827408118737945934999588840820714791332813873048450373921676066344058324883731406190074900291775812641914938570843746800369313779634959810657783329262977822179708274216503766637682509848623079264988725630085231815664535549588917193308269777792735798146176442943366268207890988815813101199499002953249027475239971813704327162246964352183396781495495715754922015931704591351187095859361313757911622992866012346102938866353838033721344030266918388954858275303103815389545390539713574223997344334271833899131731488748845112259426857399458132517640140407421379953483447475955941605697465128331665563917136795887215990415409252532302132927611831447824900919128192201819876636741834832079152487828644932044134491135291120474623246009527729707208936721825276920903687543000274918891231681963638792640122418641039029160935378952506296747852279071307428296441263439292656122325626109768078270817822017812497655931920142984135469662620761354917642794085636129572529282555454521604482713042796090227564700954449403309790939104148981685413797090300827962869380202006077407812952389281480445956567285510219580729711641251318083304095049790778054941023316058404590905032977279069249106302135791306903262175576984134165448780654715513810686779620532872580218040846271334876557775344547042294084214023895296134104431489621828184038046878952902318951383334515130235904102112692776)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [388082455365773622042769458,766340952224523030222019119174267462735808752488724690,2047347418577496177410013833326671870900437,3723878398533656460770491021526,187009080079240618456502470486984078766246232078705134319758981069390204178855383632394461,3451287890364544546514413361748224871553726795837596398741297707268319,1290435815773734367023338369506706493290720,2535592585820268668738229024996,10170087270966710967460370670527296092033661162,19797890041791246993900453969017067,23285474029140240721545706242750703,3451281306940121840387976139824935884891408102951963103582934916839666,12489680591534613516787882594708682994537511161,18499786108131754740537671220312320,308304569089632041884662017,421298987467432655768264215720366389829537338100336555167073614082,2287946543324916370087401502985,1897368297006331089499625205625895343951516141289641491445270452087422823730952477,1897368297227294820611918914240635980462211835279503115760177896039710778083686696,231611567785796902304081002957898777043423586182912078549494884612356111776045,3723878399419406447471489759534,3109856503562993133414639057200,51428270749467037511808566799599670122205145924015785142827314,2495990595001978371718526417204,766338391965153432167682184759481224514864622288681272,15335294405495960479538480137255226,28272896440117369822488820039037359566024068450842702288289046907866495313,218840959114889518749464914,231612340970128763285966569062107791635497777767966715468360987898417947523412,421299992171521224086969536897619915993380588549729350892685015382,28272990837787756040565541287556025760086881748473617945551771672614189428,167496682965135438651362536296717007254,213351479115628419907358341865291987354,3451292826878388191538753074990926463881552712890434781172434459343321,3451281305533952992905408461982597418383065866769491530104945507219930,4103816290599479792122311665905450514641467870,1260214868225289841177475704733366763346867495866218984,342294077157058116923309680060210528308938645169316970300604824050,1419774775494567083270450533870642112196642819811989097135639273419240289262739871083319190660131375841649496447212695067857143740927]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 27796881915087934437969506520723244236741703103429211445112509689474965531015267314328446472503086854697831865662901049383144040658051395128272000497547733493292888811339950578255252349513309318373969979923612570748298716866868130832582021008606956152298850911554586254957224370858485974723392257676212246570888208116090435421523175077845247992439038163120140110054200767679866808648517890021639788858718998939847088921267676351893348292164873317200666523363370356177349475971878691279475564663435433116181901991908884412180833265678924676934328593601280566534745290687591816151997225156919513597896386149131134305787367529267002923812249635117990690701011612006412981423862814280026551467945854041629379217339341884686536829039320756939019733470340889865871872956456087004483019821926503575391051256722865521933714566042504277358995053348479663323554468521944727108602159570328963652728298081903961466377537782556725944591370544362845667671770694969556545661385337156255668219714635573999097845750010168823880182042345924348234537118353037989518236014795898095711762756637387060147722326921077978369652135972571093653968546652619829493613923728930274388241911888575398196759022941829958683168860795784922286899630184174798159649560743102851446614213163112685852784808351972035517122616512333385587974779482826876170178653987477200938311775874332065716517172517156139953364291372747478635018494083794302738361060912420655090152997753858342207046963559844419676559662570443709825161802864872455597296427484006655989694864596228929246328543041572305810071983932302739196449397128908400357490151888334616859766847466720576438263155873941678196896808987238937366718133051556564434527600463212459510816547371935446549610579193131801355446527615354985890687910702681953684537028705336000348385286823480606068539906180853464845320106620623093714067760020735122615963083244418976372298699926196843288055604308897972839213034368684336036403709020947177190163548636242927895031790375557307892087072766292194577286901288127210130905117363681526972175330446017457835142205811844235256807551185817031020699863694359892239098021678576664298822635244589372571236292844318654312252628728326014377044007232452746104468465895307590883974433220843942256049896623752130469885312141011949128757820017824324978735475509083733192214222637717798573733328186194825899283053540285106339567679846786562404463145753844129012285414502231888046836500396845101990334530198682774676051993851029495424560785686821149530468207689683329965887195139882293439271039407575920295329271188141897066832780839247392319118034637890872567287623130436771515313817991816377375406948051682520808033051222058209576451119042829623376758162532579681572511164835600416767888225533878683404842526538849849721048901431397923388867826411331593983685311443059851654884047168554512848644558919238488446130194515863397922424040541580782224848981268)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1312278361629943988461210947254369364884102,304674690433802035743046279,1043089252365959596929771601203848026887682256270377596056299135847165542946941401661300456202,421300393906053246037445334832126828007822239987019339727641688895,83086648750900355681845256570205649732,3451292826878388149630923483299807247008519160636962607797296155245383,231612340943157294872964933735750015317845254303881411634525590787326481447775,1897368297006344559598324400885602256561574596949683297483457410486686467885022083,28272990837787755991525671921120996930327676336249401821542729247034882951,11419293828651806578140990650009784577357527945,127330231016538105756583729101056673570175569757756496030732666308364952436075376719870879,680645160573748110820840238288106823793572,3451269787604653496085323043730667970321949682620831947319947861867442,1897368297006344559592700044161929631822432267589251653719476729362631439298771948,20771713103856247191075945637002221,11630833818170113922263441673235195762997787547554349505656336064060332247311401394010527233995629765841384670569994886507041801919216639]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 12211561810026752703886380237719396867059168941622691012788458690247607346104334552484488038983031802981649559623758377811884957291049373240857864280025893951866169142603866855841612858397978091106035163666362763969546596846138774530937998270391111812589970208840159428973591358485706796120660359039772475170170741522550735538335278258932120102236543651492190744898369770083498748059368187684649759169640224543185160549568972371791688508038828621955789156701351913574162889718672201310764357763927733684190162151616728553681876057764238408250402395986127860601126895237472585980382978596483978774251992749219166233788499693453366181218217845871251511664854617273925024875364227755602877607328169023250906974354104627809499269812987325637311045456783413743816950242075788678133354196430672035627782825384288945182725616520413159756260321443912077769311679825111961891868734962023400743128778699167068323334076679630718399444636783211029148315333668771903160987581524230136672033481618091664575608134302453803915624624092840569025610072000460233160340577967014324665424679368066347006901431601581197906752075632140507724552773795637324264716137801880000851572465687929720931405478901645707572278037502992325321473813110619323530704305575595934091515118201701590669989176480951225229380436443771316142628922935899216493721182901290003544106844920402924020442532462111670439693316054900285278026957310590507993684985058342622163346124170016231567617655335540280899036915315377249173344900959430367625386262387065892268732980030279111810155963041564319166732765186634232802832183451578420117986168910488679300083072867306483503391817901212049716290962201664083028996466450060870714201129670047357448909603259281357406191652004812377543026278417940248511213720609259513844454407585747306683201554422335670294451169710889894595793215668923017148920782498544574919490334466512075541959703642142928105215364623745403992798117578481647785839541488912492158489629209905559512632950794233288587129943922533023166713662817006231847077718415583248382136292247484031697335216128504465484641743152036533460445185943101344874955724983754048989148577616009431030219714878241082450037864557978306140102321023090336913629394592560179093465057759778764841993867761584770154941819437611318714712607611258418145017925765325542454039363179293348144534842713204527059516752537909774802258135771994883432096495614849828596121858541339237582217324268649311766139554364157602629075568046334488147681357993947502456820783499724861772014418152322654146822146481828127971785628123062728683133821623198539174727454284104183229768759217005531175125868607699877446920347223004931964514742870595294647999659886022932311959128870802517248414431306269145232003600788158578324784997326757244602726178584097075862854357216435008552691148431637262607894725448)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [15543189160841006078745183176742991277514057234698221239738286981576781129930080730226,51428270740485014760813468528335546006039217007196520968011057,3451281306940318059690911219002795391483450482205603196663041337769266,504147303042217865340861781,231612120114245664180218160053002990843311134831588034537032363757444032019813,421300393906044261454702595413731210974254830667706509745950997947,309518217960358054099697106,2535573241236033225218302426579,28272990841080171029837242718104645401874319276804344630360204888962416085,421300393906005338742918776510077748907501334262505914788882595310,28272990837785546181920773194944421394891952959120871489901591868254109176,21156363474580835826847469243967099055629892152401088203091919328914433548580954388886324261742463532137713015673944579718655]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 7314782900884064580974820626900784391246111363191168336407957054685163374963107452919485847889846849692326735983348654642036074421030033831507073464493693522023799588490710190406480301990006864360005850412195692388617546595753952845030600632624768099772251445506055357059836762255881252681591195794153608043258876557840821910432703961837000165534866374704230295712181380201558045180986700239161676393834744741944094752781727474416927328227835902475700822762425389730624956232149312788249668257676770549130115199451930288998975944687074770901874788050205270397396706194579861579693391009091590948364232469606479044348026433229685478150053304475155588607805929617671052190206506688474159230482901352823871398897848246646313297654665208566953428255091956810387381200926577188148645430024388213922653747818866712077043164270472064051506062525596917593059136905295013467873720914183284785333090891609095627409782923739422903928729778734528343702679472057973954540661947644828069031627965021654415699107154594329482309805905888625306426078192096264219305283398399211528320002185478404939139429355948579460655523188114572313021472228304129909266183289326342470964213875414573549530197372835654827250491769849198434576498473067896777470806553468459493793443011204700656948875877918777857870976459477567257182843408155149515296604835799941325943262336383727222933202975870358760518267494213447952574188649805317652277614096271260967645795235216944345586966070859356436857005259706113802995622199137121597784474439900750775574753472025658480838922172449930031045092479558637688446570553600237133605023740170292594320834814240939993792990488370412598772846713590719106025004432209080487850873960865097969197819398871428921869556988899559155383090483181509210353359834000922319055324289521620917756814535785211108141286379053903373540774283474044997366434780094087350782157076419978840982182792504838460159064547001607288816719972366394090942348567582549077628584399419342956139491593258793693395722274335013468439948454270824611973402711119300034454744953075382788327560753420874883376498825629090615681040002997079434744558989482912516048623257466494898499194518473539739920748280166178386873811801639485926271238857283232366986614840242345391960713166647449256874676703438784415212133802031526995673961080324444754827883385159631994102343561829406920713033685163658363488122017772401596026154799020466017893789404676101189800840232456959823338982211219207304490040376823608664933028867340405759698152499310241029235951522793854747566291779727029286630600074843451699464105904737960757796151070134552898104699825085317461063456796910628804780719757763923791614486015327117160141729259810610497293391152643053176798332673652511494882508885590717192845608359268190677982248304742043383131626445763255464)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [50624630054905313840699662123673013175085762064699140357406359,1897366487975900469443604843281687391743126523367824514820482165296017345927364288,421300393905969419782553504241782786466586775891690761655400972284,3451281303725264870909279789937888892493449280198939594141244561571838,6277865080624898333568622445659340553545971044951994056703]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 26313094978212794089315645906808131778492722704762164907414263616101361688208873885622481349449555125707628332583234835852792612185553192599575126973358118683935428993961474044738219875198925668505418790811630450123657036500317347980700437882818891090905874954614009590485332484847614517202203529424826041492411444395599474655839927880730828057335576737806381606158010974366186871570420633740879199037677755769188974829624710751292789442079301217290342146742799461642218035823388099483214108877806152091516071599332035539323423166165421415047736308100216220415833068597503644554755350719602748131670306953857899566350751107819365224143082582609848924276916317693452300905870829575189548247770991158630964413992643883386625502316907240084891747380922896368446769863942677533126015102414477890615591840150108909114545070738886962983805852126046402222738957294133245549770468071173520310528994420417064336679410723201517732441269591134600390414760687798486862496119026905656425360114930955833773425812939091421540196449098053041990533587809926851590996966784720409513998490167005464532818493399745091185671123682034335736585892434960777161154317477090328050724852604833266650055353900474461031163535303068987189804791005689496601744004695674815413747881566359174665920982043921201862635583301376456150212164947772370179701997418798397831835328261996808064422002604730955644431862857193110527652788211590551600692783351505632474553781318828620172160423945088718087730127416901386910299468376078302036731145453250914057850563863462288797507644031909706183716310710828229539501967907752216839955691541684707927923469055505931525583948480865050724929750186982932642123419086078471839837617297292318388766853666713641040534592133646350323757214730028524605619292922016723780726217048320069860326982718239781344621680865056111687128515176639802984356164855389732619845319661930771032551815259637821112525574571408301118165146305762819507132116996430084809818806070735012518160852153839590015034312030483691075906335613041189896756348246538089741530293675665472097564198668437205483482899251149659150094265794228210354450822190072431707041641404636807636030772382573963855389631360736889766598272775247270310452182501972773403293366554120738448853670512307419064043512066505271445595573223920302655061224893556369678364489860606065790771122633144778673897530967410240605084457015279337907267461512678658308960983886483188204343289406641875138294144060960579394107005565293943110928186582269621156792738951939975448086946521930051065523807436857330532908019312670656884341271397087424762136505440318785514067949636813669633880293820104943835981047905263917216537302800422852400783933724247323227607838553152614006202820959904409733259437586448299577274821588014544752094529057670871282888491868)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [10705305155728200489733847809599589240525963268,1897361962086284679672229246480391527689167748798478163927513768450970708133986314,6277844106978536916317652701998264526525740817728846872587,207953688888859986975145996,28272950397864540236924079957646443728108206654004905807197885873771167764,10304662507381364878620179015975036,766335836433808616182557345210467535183934344572715230,421298987271150496937212555491073101927420514589772011661895319877,1812555804917993897792707182918,421298987540977466818541563797314477764820437965115544440318902724,8544958625437105693581080291069882342009699882215945766824955075813247311619971821799347021464063]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1258118226276500715298525761573526550520174908562754074629385488188125724158476341958559438809882735491665541182211362344262460268912539800894255227027487739951172429289605634165928027992138747126752331051290027244310757975366232690472088828737833103748577542605902830194559944912697392126061696349993132596723807614804157347407950266086172411643614846254500458033950796688190051329945784411140949333316222472921636142024493415615782906124960155687758640600694730573038629317608868141271544706583103650575829152692101689398856701485949138205637845951965525171568255865020604397298720341233481294527113352696539118800992716258320527157077757926825996425417931486786590684700093657443061716004251488412618860392217844440235199057331143036249040019534788405246102031303894480231085202357999354427227144508861412283734718274084175657665942699082519361629509005753382036789876603499140945359077778370904234093499979458419092804572140815975737845016418009547363486473057252931167992108720253190738014148557015230032714413995394246773937753044482301197626713591033626746844035343976083786088659210768977477979448301059262465644087747555852292368234782457897228791117514803181311386379521660022473057444666157811889356932599082304102498923712469462048399105513456755697229478776110883493413567832699344977830924129243882278828560130053503880993548327332317110996838259987651431926751086037107942520671258958523038532975833173940194208245856086084315901801509958418004398019715274650618565492788854397807370154344257329176625237045053901410804201918717221279952954441515037094794242428786115216118040601136241650708677299843428530867072586387435812368905894291988799401391312410226370731911837736512167173345677905181554591073752596823744921707444552845884092627777572988151248350028195604190922440988844228311819093247231533111825201408068909849074679927875810695537283667784017734374332321848538161951565026972829257123380544974729114517018865133311804046328929691236633491218891542991447246877228027095562752401138330639747656867087076866384296532947016608889834997990313610004473406131852975144558009982467751505016363260463460447302531560195858443014098002750460320921708985858094707850556276344276612340815184464684925159247788268589450730571608378988596295330907109123886351042180034074043699173542726180245018007098611616134585065127583620679512238444144854462665276558331430633168170301390659198691772018585050093483111672838513207786555971305546945790254436062197320760967939868986371480851318491971634961260303272914455890089086356400331303897056161903981023183722311506322623965446125473373205949225510661602219179828061798768196313863382295510417017907382077297263422852443161965712054858054074061327111755790209198516449763203709937727216622430640844322028286)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [15543189160841006078745183779491940310128462407462298568221258672125611573716906623810,6277844120132185473101853476549064614207636729879449224003,231612009659326066907624901990518298999257013779591753763022008163182037615450,309522350283232149005583195,51428099032122863395650383679889739272153150500791544255005625,925118485478827253831927868163346334254457559771803123947836064207965037978134994767263210847726855963619,1532010710505610275416343811845335358072162133434545778246024901963007735192864451206090376191]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 37556100274148402763402345340778793208446620970330391351802685041245956133495689098436977793662865331518413973111392166683171966322849020780429232183914727834563812351909292959744909099242246572280139569464982431584355927548845705258646089995240085057114527068691962374388369341505255109545413802551777606975416958768192624760089638390202345758851064965066800505571759577866213121176141380254320978663289832125595410942253267517617782798331241237040616739537973408151650930724440956889088638841943543914090107254892786640145604965994950024967588433706495953021862645220009988144516288332619213900076601248122176294695462078619993605331555849601667675207405780413189064845992790926962431067897063957497275266750725813273825459159565038434152063928990344904838182886543898147090576304527523134662812931333070140063663412068869411033665533012551377411145235040464136915364660455514457317600079725299014456167454855893260167450721156057494882862756667718919939862272089840947994920362400412013289976961626510772351899436212773083782560316749788561376618721923341473167337680700468126873123594400972416049056334539226121919995477262475886916190119417288313497110276544094773412153475331793573640148222959815497313945230637332462231777507898532186315760478051506983065382336247423372514545800486022050848115440944640744586734451871205516025595763695594015601543472273970078635067763888432650264979266627853317983853714057885492178205487235299235997254107640049091217220380177188447569142271533795963590851804638561101850754035847426371848328384063003014225291110735803154959401874498089744345048226534499536180506926986653448804063238372871593500985444400499282860832215638864107902099883646344457753421682632770173372748221816535551971772744056919167215517119769496946416764441552038518986210953885716115227693645257378879790154590880318980996797907531879330689880920231347614159340827514361634004965200497587331859463952861431233552141261457073171949694187667930906372558540375185988669956927314212562052656048249961994099396824627657146259341897575657384518890949033220849185694228292476513782468438205018235216119237056793808702324378077866108705421081637993709663301921939257433915505637399535739689880353815493396784611519338728788869676293248485817108251550421601474587822101941925590023774012614260025004777907776297598549755594251958601428545387519788238398422084498723161456267030659734419506007386285452164560349110999891549683317962704130254258627552253818084685316035778483267098847174259874268611255220336947878691930451526362574509106808097104324017035035658606441822925492897708284174900700041938420878495373614821759103591835805202239002134327744561021765901118459423572112170077441892252051466190849194111393261615427349730277609500947689596653556)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [25962752096817538851017276697527420,766338393570823422009503598211540391239855837807560026,64283799614466589558594801346104677695276996993185310483334492,257527913670269359289582941,304677201370982373080876383,27585225986601521151314490605487458,421300193038642050218521699455093414322535441517932939703542007267,766338391965153432167682184759480634164984676822730213,51428098996204999156606113562116178977139946223980742993430004,28272896418725810577313141491022542388136848156848292545103038610578261494,2085220922743132195832301650046108771790939025183643670883928150503999157525016162730326130357415076983247104972256659283527862535679]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 334463769877079446381816331215248901195878821076797018168024341630203640633650440982855047588288119696513927741411350622714220230875554632881778633706357521037773703488702228353636291021606407317636133111011848999442771895014030074263568983077697211578564739796735589970082820234737154949459020577337683255320095471709735784788798398322149804892164238260149927310275320278691135767090678842112505030891569834656654390848922294616077135973708840899061492547343827794899818009996874521494499813285466123157805889250179370403354352654930149161475511403528899836091442668452865934172607341846384602869899776222803680673820434781708450126684045251875575757067884560038290875107613979281279334672516828147097163098763472282297414488548411303375184697309084954321142938582062733810002493766235946503915349877100899170497998813957409154958970207680208632467647629611620435002870047657234032845428712109992390222256743843042615863850254290877386691482918222415964392820369974432601542559895757389161645785916098110352190308949059914198685021813448152075552720405976950051527447120284354600999092286278532535511389390197084466455105777161106453533025689706029268411069841258955775663375484595562747883186208125965578800879735625657465440158681756344115708573918845046275982820352468402076484151114412581105731633863974174818733949579500132550773476057652736558523235224789496673785754358952730756596333089329670812181834314476995423006104630390731222230702807362899949019190693368168864719788226251181816735747356742914333267840211991173627328218952056175470390663297609241002231035597883590598171860804693870802581845554154164728655554479831255127866747528331291187429193858276772017673378398925637804263013141847916754512281526263620398141451991423419087988920694579509286177737400511742528919982660828216454474331566776577579288013422722396020024055463806689668114742025511163799969309052586991781444632338834028801156113687080169504940755739585791633666275880108332296090376139685666092547298921298078722659749206918183561270172250368006069420178277303141443088127050258385155797295989597692049359538231712613390025391469235864118026676765168745607297733318402890710037566620680304960913278881275919598511544730510698390994590456253249984462295213129488465224996826813201785883076127384345240217201804772381802159031586913175089184407083679276522712851971666442670490310775922600063308245222909957209020169958805339419534079053599814524847033258398436740531227612804527794698813218425607583854081309475686791118598645823582372010552783229269707248289290868828426288541528115143923721251609842621361308753697420542590661438211803645228207982360808126882723084882104531688104570254341022989085354425067157957248240250897943547315019053071886690811385646282284216550334636492221)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1284127959085864535948227415447436523768090393555322487,379621450331966111025317560,93547390316614302340156252099471237663440501655225,3109858921119466405711731148474,276871021986040802896430781,85080734083956028926662957472991430347,3451281296493970105971551280831922449071956623200158122792550545671884,231611567152157516460793968729554717393634953673982369300939554859569692722895,257528208872237526721677008,93547166987933768575156500978236883360038584764119,277154422952923298767151708064971572954,93547166987933768575156387338324341799770269140699,473911613621687650901116652,766338393749229383597748583335363656683740325632460525,93547167009713834143498988894518856639869415769838,766338391965153432167682155169813158775106121533146863,766338391965153432167682115517046275415269191170574064,421298987540869712129564382179385981402281859170117899980282709745,6277844125978192022425465149413292532424513268398951417586,766338391965153432167682115553314050003708066411759347,6277844106978536916317652215151227872301489366384405038836,6277844121593687110432756394723034050277792164421103961845,6277844125980333128082780620535554288047741704131369158390,6277844125978192022425465149413321546644184019499144365815,6277844106978536916317652864287377645852691042463424366328,6277844125980332997414351722895184318111892450332375959289,6277844125980333160749887844945646780531704017581117458170,93547390316614302340156252099471237663440501655291,93547166987933768575156498560385244130780235351804,93547390316614302340156252099471237663440501655293,6277844112824677286447338885263211552217630282604683904766,6277844106978536916317650267802185166423747215792408545023,6277844106978536916317652215151191604526900927509163853568,6277844121593687110432756394683417551169020766365982574337,78947109268329875822915205430036231779144952457921863203571463,78143640246200380685144224383865650477883850961030466785920776,80554047312588866098457167522377394381667155451704656038872841,82160985356847856373999129614718556984189358445487448874174218,6277844106978536916317651889988826917830544821498778928909,6277844106978536916317651889988826917830544821498778928911,6277844121593687110432756394782452754311851188357912512272,93547390316614302340156252099471237663440501655313,93547166987933768575156498560385244130780235351827,421298987663616038281788694413454530357301930116886372320136840981,93547166987933768575156498560385244130780235351830,51428099077020193694455721326539000187584098192834288252012311,51428197180680051937372169672597692172328117539579830389884696,93547166987933768575156498560385244130780235351833,93547166987933768575156498560385244130780235351835,9735178013972091181724387997583839487354380755935713969948,51428246220537359645815637139702580789262621905316138651141917,51428099080030888494637744475753551713034100748164941084542750,421298987663598076790970871179786066710864354920229185571072689952,6277862087467939409889604142643789156384251977277478192930,3451281304730189635839403533310323828422643295065497008081962389128997,6277844121594757562537833481210655950681140675506915428134,25962752094399687247816815367079719,6277862087467939409889604142911257950230388394160970188612,1393958759223435822679073894143108028843847,3451281296493970102977661652751755369174280421055064938250498302166856,3451281296493970102977661831179497687358197184834508230007099145242441,81960118101315482589556384356177975694608928553405964515985226,78746242012797502038472460171495650489564522565840378845382475,79750578290459370960686186479208877116140899436954624367445836,78143640246200380685144224386867714513618696443171831532144461,79549711034926997176243441217990789963401011200142244754409294,80554047312588866098457167525704016589977388071256490276472655,78143640246200380685144224387192272686194083580582301023520593,78947109268329875822915205433362853987455185077473697441171282,28272896380878603083593012664538070055344076843416103602225362285357877075,671417287485976433373645900661098289708460545287761941036566234964,3451281296493970102977661831179497687358197184834212901927144076232534,3451281296493970102977661831244841208106878650128286897790214269224791,2519867473371152569933365427691919510421873541191603106517560196675269417075099481,22828256845610427057678524229368173677520827290473844654252509818141758994428038399835,645089214568837136699166393737521576372248431578865361356908840796,28272896380878603083592998412711371679492152336071179865319764952514447197,187506403315650405098657852735130948637222702956591179109385234255321124011524277286881119,28272896380878603083593004259342341868662682569059322088580206304386402144,28272896380878603083593013760842747565932318885713689264721362752941901666,15543189160841006078745183176522326886868707716769832864203583677230705522212078536549,28272896380878603083593007914211695709660045446835937943976556591376680806,2786652446973929084189272977217794638369176269750211208653103212505071453865822056,2327189436880258420748543308694335706558281023000484705511090572864846328195008361,231611567152157516460793959747895468436382374152364977034574931974478111754091,231611567152157516460793968729554717393634953511713185323453912030771629967213,2525685431496448285460685866863,6277856101157232902511251180330907310450787262125667436403,249913362429097902845120813522861442933,287758586387105632583108470,6277862087467939409889604142643789156384251977277209593719,6277844115382305151776418991911617174099463646956554733432,162184639830034396645680959728705980282,3451281296493970102977662098891905850529421327716384140849744096184188,51428098993211843803352424385310404863939233206068632947181492,343786037819663333766809954757206764465889149633389830708449166095073806305214,1532007229242955391527236385553075727416207463537963778650633550250984181159188245228272142305,22828686673089197151768749737040336823624336602439425384818686372724346716252745418724,83086567492464192736482694374255249381,102811498417864370177608320849432036067638073604428809640477942616165708010160541118369064660694222847]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3054141811503080372046263216190467280028750403719185182533296274115912807753697735071012295115798654662284140703603711284324901832864270469616966965458027847769195132908608734693134352048485841608666239448520601829824674583258835830587013113159084500520900242158284923631854567748270112192094883363629584289225082878449852044029241445911594314783393556258576490807615594807653488234888274259420491540565954966662071855215305308441609136364390604227920168488574294965590068951033255338162598813597049979580889050418290671221351070774381167848968961251926606722779834509595053661473862087444010997474011343424524738339874026888617953191276099553445762693796317588558837220973978175109212318059333657701617684436016218203446550143093658620540077341379967235307977798950625820217491947016989959203651935689664297488901510779097080159044815091801698162773287512327273765784031054387006584187737338096868417940795175195292654412896322798882585073523662540430351467486467506619461632241283663455848782949453644281662237960940146426808274511741060323498754448502969180850428421822185821120949167459279805801179933564744753046109222413896009329425624777276668139351931994670842809433159346967253854025910308700055687953602798849084148837512268545025725846266643020494968160162244009624026063094007348494999341011052370812284511838000335843123522653970540748493361625942148692525885923511337070293743178898158045362619526873272006107537289146924395645627289855180641997237240113412812425264255396419577644821367503663511317133102532707477983517012208114705349280578498885575811841603126044527322756738297310052725886618141857432771907609733583413802477073012283914794047650657099183058815436484018303735692603462491644924748577807282062545482719832332967920815216623509308942530081455601901160409827742497372793637741763452511051684652886062978369740026644749411231513687185368479626259054709447602071936326787694563297382871815423194933152192685050660788605752777344362103440426758319048768677056663763193603951707778413257877155282941512651440725644632275118792761990045207278296566211910355894751476740263880345467006012233248406510686600995413040062865941281788650170315845210280152020196021737133900297684227493043841254816453839249300970714580622703226649169382868682251786957923273449360087361776538558849455536558554648518598980320039714676624348491125073817751232848676839217814475986734097530941323738558237902637040671707046780309678500521610142830830817628331980464240097959615536320480836089052597274787466346107503987227997628423442868110455733980927242724194432682228406822832281719415790578406659203584383017701385052521327262089923520264940764466680378689981134031296507714820050414335823243708952972312120645505920498235593828579577925154170524225565627852047681249118278436306752838364953527883124616916287382752775752408265026824032398596171537562839107455271532948263393881249624452828674476320516873594238119579700901199071892825384734219193299993407582918141428401328947858070200561595216059794719332143061776347093868092142622936584790413468416629196113607187535878860303675713889978303621176207058197622922935622080472042330268884289922438214612301034177237628397074085226324575700161858990174553114675061)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6277844115382305151776418992248336864785087081729116522532,18777929880390946982318838128191890387793889320,231611567152157516460793947769793468883141796642978397812899196700922076907561,23042055367062242984571076682074154,6277862087467939409889604142643860483893107025524409944107,4576211408288335917,2535592584787070889605378656303,33059411797997385599024,3451281305131335659636261745682089010772394628281205500718606004963378,51428099059071857595625041389131101704752271412963319821027379,85080734083975371739830841334800861236,51428099047097775171605683695578835485886703309057069211895865,33797732176031713478714,31436548934596890380347,302267762221753456221341756,3451281296493970102977662678776611900864609352518195267467437197281341,691534862308865551617132895362930908645438,28272896380878603083593013395467338209280242031655899973244432989761226815,43844125927739390216657416794692791455221225014980209116493095341291915329,308311653486127635640928324,291380788206617160766244933,30505942512520507894598563736078406,2990994923619346664105025161335,212686864563107391414068152513990543598,6277844106978536916317651647055554607382931640572286257470,3451292826878388149621423588836350303610637066678604801797297751902529,3783299521305122719464814528835,16771870052986848982499217930693102550410676548,64474454428924465145944010310200117575,30505942512520507678364206554204489,20771604168764290551527236701276492,20642932205749071236898789612845191840177593653105495617795459910334749386516506134864,6277844121960177633252646935495463308031603727107829451092,6277844121593687110432756394683396999430087317670012569942,3723869935610197326985517910359,6277844106978536916317652215151207320562555917688435034456,766338394552116102435514504019220139510705753670207834,2990990087325772395229620816220,421298987810729606719823788003476368764887556766820733835369433441,6277844123421857698323209581624342088150042809288975370596,766338391965153432167682115532762311070259370441754982,6277844125980333068193084042450384718493810796140163942761,1393956765138023519500501265801823294081388,5709682305021128614982271691762444252172274030,19064335866923076982772066784725948329447880296407921818900530426740804197562242451825,3109815400085126236027799718259,2327189436880258420748543308694335706692085494191668444360304882500736497230891380,51428099017166952969706832544022673688603922179529110715287925,766338391965153432167681986689074348504140692962855286,159656302076702353137956446838908981612556554385046322517662675688319403616555908868262276,127329806028061583503383327420901318867188280386806387604881508027316296726899437035506056,22828256845610427057678524229368173677520292050805691524364003279738063829161716140426,3451281306939140959427260341027255602746850574172637920041015618488715,28272896466445442739631110600022395819264504062958814712202831310760102284,421298987737184786535027396694006595554928556874339277013013940626,421298987663469355398835490848053662335742753979837630695764576660,231611567853121066923058058035383555792510559814774764466219110357174127085974,272037975092747905303890330,28272896380878603083592998412399128577611494919320332330618339136026855836,2773112635984218767575747283358,231611788803457780556891045049510016790425280947825643713018506357102707919271,304684727138066730312485290,28272896454934142844234517557494372502347307502260058084752975920318302636,421298987663589090747618507902881139822376446917559846797206014383,421298987393857905127176563666934663497254205683087276982385166768,51428099080029426814594451984590362922512006315480234947692978,28272990837787755991525681055640051054545670245775795817236708658212948405,37193104151229019244983,291385215911671575235217851,51428099080030888985412031855763978714628644398056982428174781,28272896466454884628680582404280052473072001954286590103747804206132545986,421298987663577120684948412070729469826649172992169951467477584325,309522645683349901532940742,3451281305935859167415976906901842565271027585561239643437569615514057,51428099047101795059464350851628125274763763170033948701936074,51428098996204999156606113561304724131833147599889149155264972,231611567893612002988869211308003994185421752789879466482684447492004459235793,28272896380878603083593012663868987799056214495925048628495131378484955602,766338391965153432167682254165121749558245350697781716,51428099056082722486927607669822986938455709038417780231031254,421298986976911353090917282304843422168183110962448237871917615575,6277844125612816613092739419337444853036393994164974307800,6277844125612816613092739419624646942150602217941571127789,64283799614485223838291576433065722646676985729126791503596021,12683466111547924767423003064170178815425288263130228503492422727104021407252346327609044160662007,851205813292359882326759819173820283613671588980600233463578303876960215698332408422014211429711028734463]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 6706178913299978298466033947668526717001034531825715211780906589690229361599337872781768504528780429131027913873417944256378285200482983778016390209058123728059239970515787715878179617406162352745052936552885843448102163993704343814876503299170563250854375060616320557786654120195574185970122377065904411193784055207082004921786439003147857792817784406850310721091961310618917928755552608949478308215665750163368751938755564982438745409248773605145313070086037243362648264061155454250115492935539785315160144961484875356196882248359465435890386935985754662642921737693959165498533497759054477344397379307413804914648219718973140578245547994354934302623617908426587177219403316483393839867926368752841627162701932504484419577430315111631790833877630594284050301437478057979129263695918042496628317915748425313845860344775041357003721081495398664264937306932869948570169296643913846426521536930105033257399178765727439952114616681435760247944405475771246922194635078283622786022664807022684300924139420795528298450074366344727467263034702587031256953114709055408512637803241057075232417339118043695080323973782278439774355422816345196099527304893459841846463462426764903995204822324676298543732470579797125164120062248662273468991399593165496269107937904149045140525913608559227438184285052795167691125586057046596947627973933743637628553709880859248727037908066746785439236727634631253747132657516578293486806043386576834760904742112080816563585683671549323461703586134355044476815459260429391833122221997478363568131568366860902655394339004141378762466106403826051214568673409934147544129926942609409449425122393722797112360782265762608126663503271390873245120069263489258298756568308770201379642878314461932306313550062875632432825810016035364321488442639106074214868445723676184014501263164047539176828642305953587272330698950363744828950520907229542970841666586605130706440963874689753130951511523631471108341783898531119915881372531530598951192180528062808612291128429444343796492038608609633017095138521977264948582696998573596518024014748076803581969441695209105719593300883981307815614796979950104923689899367169101143081249017873846394855577812229414152472711773281612177019665914846734276358269754411616706668299562841718281010095099647353670400351772264385928060587778025419276212244885476849892901607112986033090029451642508017793708632177450610490431608700155806677416894341994393673598443110896851329327902583670537501167547099340408379967844356550809181842779911078414326187880971106635779540527457339069170848574552023405372067096335027726739188305271166426631095838295953319803984158090672096336481386814338090438065338819051322191912597214766643731552866479314095721748915243354313136132395191617697289207147820766250930911752935579907445940678635295895406190630744834430935812986609861368133227253719482176340311873013008163360238285323467519396115838174610019777619459655991669697278775500250616227478109541705584172931737717578034323698842013280513018734026535763016800693501720050275093209777082561813697730536033795578238835019108543186681992696976451171773024730179406553062521941155240356146387229220284877840257116672435423788899829815068084)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [12550203221958290396942450904718985283369570039237988545200867945804917434965769541608049694525975,766338394239845777965422292385076390242428932504603168,696981374102783336584288458179772557347364,23042055352555133149195526585764390,1897361962527956005946824578390602724179226852398997807085424584501806623403985451,28272896471390193023551221057181855523028538149593560233350732324801530413,51428099056082721371874012195675252950067987591200558352878163,51428098924368174418474202292679232181324309467613701547674196,85080733776914257448889236381496035950,6277862088932072551489481291380943015767469360945317202569,28272896474681000853991547635366443267028558507788040649950084364262886036,4169564608376640435620763945623,1901704411084504243353011374744,25680714168521618999962,3451281306940195445077845829115568872984254212137616514551815137577627,3763492480381408793662777608861,6277844106978536916317650835541212015486475789019390954142,83085512609118574784699723400453343903,3451281306940170805411284538171728911201760759829050815770896020458145,6277844115747680561109144721838950734399564956336227535522,421298987663598062175285448290217607932856537793088052303598897829,2387028893689268060276178307751,244588336937365125875562251695423998632,3451281304328749435755326908610603164195647839178846402327226203687617,3451281307542625545234164076109697228680548647000499034549605737876174,5709671412662073766546101329695450004703857462,51428098924368174418474199632518725824027435056790210276674359,421298987737169836471321620866987552148911178729988570046513728312,43292821978342826783496271003178343379742960835988451296077101410298940218,4248879824176412696225369836347,1257898213499882221279117069119,51428099077020193694455721325970884687934852457404885327858559,51428098924368174418474202293247179270352442469726167229188992,2525699944805182400079638383489,308311652621324353240779741,51428098924368174418474199634709820279694670300833388256218101,3451281306940195325339938392393462644186129199654161367768378068880374,276871021986051799087107063,127329805990968308987284698569118804283722571631309420266690489298958279204700779331505151]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 7454207691429558065408553440902608998072721107100956204442206151331742962068379420944990895194094042535435552217040619075074710846227799537504654558723942498760086237524452287190709875029247019536114720016780460570688431444122936941909941631782773244129608002693894513332123531888263359942658820333583128241796654157561955276876863595340391485956529205374025186248426238418708955148624695017802352137723512341159739274482241436990291914780824981026212263302115152929182109120709290757806274740013987345595707895778193742163433545858969726616842507391997700869225524930417168722587456750154509162187215181875388918988733917512746722115000139791667812680463884648208783656527986642165531211758674760125571606159834323798424186620624353094127222285888478262926467176378871197200903341063931552481856434578536413543916240995939331717669814732210043919594104701325351086566121414472798158003068278689760240879575183105066677812309999645835891933048815713865369287049520024915441260914307040973334455687091374715889752572546986526924613946965475604286206643937184643369845956694822846615931239024688269401454150259276314877834953148967079047403639318790097612362292601090297297639456113639922323848891720594072605254337487435209659170998253345915187413454081207766622700810621228854382943438063403156308843938947854963431334506878847630323283376223360479060384641801555317726794479358392155757751110760777937797899084166071484197923270987455472325910346944480039217510671119045361999819875688746223795133217920024741823370765137287085857261739700428897146796968841302804570888809906208352939344469669019052105950203092317984786786046715850100273742676960602579372264770468360260485329016923887623465822061928074448600732772681652866838919987422199967590913286101562908175257627934377512774628156888080126680219222517035546110398543822208248523745584107120446318556363387129741958697121999046328077718843673442736212762762915977754873801083738540435066800859855362131248342499115353562374127827954486157668252195954128242184837171021716599850520575931956180080009434028188095147250468883331017540442786994871116807966300451500518139667308007521349202953052231538981936542874606868995922324596077821411542769479159705485617790056999567710464495426401945159364714207202021989402999579253974134251423157609191460104698395330910947578711504247234788271367722349500736258740457300332958502455819032590228174475356006838874178374136553210707133629786325234136204177033901094123560371526021654968901012375663494065892037112353927827707061009812940526372330870966197386453408405283419254986317045397833286199953693774764343152676617622106489839048020739554896921171745275914275121134700525165901792469243471063197887967306246210355834696298748407684830042253416388507271042435840076809491432147605734575175805566868003514158418668712986299832422194861748910506995366339134054071081818282213477784389357675973251607353451891988492316990566630495314604632342823987080617768748422961257335357587796)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [6277844106978536916317651322328946023440849005952883412146,51428099032130171751298026169831579598516846003572331718298809,421298987590050264546412214513156171183578933587861929419229547706,421298987540998425848280932303565632506510431623867138174366960827,6277844106978536916317652863990203127652481742624676302012,6277844124518474461045992297558505193139827262590808935613,6277844106978536916317652864227887615195274755405308153022,51428270740484282404324813235055060478944443659614825625865407,51428270740484284456009707047488906921801675141776172638981312,51428270740484284277603745459243921789515928960589280591137985,51428099032130171572892064581586594466231099822385439670455490,51428099032130171037657844269234824542193282389046699274194115,51428099074043115885079621646321838363440156622452057233607876,51428098924368174418474212263755182216670461156345554702093509,3451284599355528013751419934056243184623849446454216803258214294408390,421300393906023309368389458339819435351780331835337559344843508935,3451281303725264870909279789905209157603841866144259715331869631237320,421298987590050261988784349184076064020121346591592336846364789961,3451281303726025069519320922901051647485429057789265186928489204206794,3451281305935785508845291595721338342494879363161029371378883097447627,51428099068051323655386108918574561088942894082989521684581580,3451281298904450738132674427956981250246676850679123851761821548465357,421298987442909729209176418972021872403505335575918488512839470286,3451281306337691746217967528886080805070889356031967751799847760350415,3451281303726000558565748489707586658326105101762895456840581783669968,3451281306337691746212121388515951118887050096707295234384360826129617,421300393906023309732426806625085710937366703881952647284846939346,6277844124517983844651624623849391407337828998637677366483,1897361962086365610528898189200524039258959409897414265457065991302984869457349844,37193103907133142912213,421298986388424084836140741420165231407350431888300949988770237654,421298987737029141360442768432010192344686638633364390213059529943,28272896458226558201391968571298416692491777913118159756928200471789620440,421298987271237308673191397580380196912734980914672711861728627929,51428099056077240740734021309731989131945301529876848605842650,421298987369296062066616454566860801910562977708695252997027843291,3451281304930468404103887961239343749229878023342573594137133740641500,421298987442789997514192107627207562963467430035754761367527017693,3451281305132316552573983373176310671416239335112778007426541183487199,3451281305131335659636261745682084357176137070648215557510074412748000,3451292826877995800831408388751718800093942355443968273725534403218657,421298986388424084836140741420166042723541618583683992277207665890,308308849310788272138177764,421300393955114052509489474990832280756102539204809971855069727974,249915310332720821361346822058496773352,421298987442792991765760792295355355552489775780777340677301128433,3451281307542895300373067788594467104290427535236119593374847939300596,3451281307542331213292636515508757490912113770724636750439211401661687,28272896471391398300656173882998127094118542692568641545291877770249293050,3451284599355724155218065964666755813947414027147697775370331055115516,297422760919493896913407230,421300393906023310828553034623262899590130328419164912026796346623,3451281303725264870909279789905212481322898146311738277542429952232704,28272896474681000853991547635366443273010327808407136920622164220664794375,379620269830417386161753377,3451287890363441032978045451741833899542111312315575067758909574794542,30587141411495981003792894267411763,421299791304130985470952813933329576908342535825686385879398927677,6277844106978536916317648645011322289488060163444951666044,10385831787682522525606837301988789,6277844106978536916317648644932084455567238908818010066361,6277844106978536916317648644932036098239306418471668993467,6277844106978536916317648644932036097648956538525397732796,51428098924368174418474177699283239711940252071717235447352775,1165323844512709942446360519544824777535195316227403024973615134926301000614389422782480469453,48594049806134115807334293548869735466408951553837663304082176226332802183949278966568455269197223194097636431149726679902278053354665887794210555058594639362837995,48253156461179553567143679552353452979440472542130823719509861744063236107937204931775967070766419442159689059839]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 329517805640759517676129180582165947106950838679515685325714246259669994775822145619294034168534976344374406348033081209733387651529732585764142524825252284260359296039131978417510100863184030858148387237073664149438095305308491735324818599975161225722227730403745578154490319147852824196095891114821300526092737233056667456404530073520106263622449264633144162055381017813061968423813440360031394695243767834334042873947768575556128476066863396678187205505400182639860175870536997678735896079743539984733919942804670496993695087322054753961407944690398687920289584125290584908413821143092748058520774390004060058694997897300269116413387409288786143511003976689596772293023528611164786206073657258948048268725678214882214668160286211739717897503076885289450443500004234703907852660797346592368897556500761005960210580507434674094827496709826211008516284226823932080475059204807237673346874423317611909546590914035505449168766557665356720273619367650841517596563630962753917691681645551921177703915518990505405616445558099615841871870444810237909852721483470588057955933991073632880627315530189142479418081151142413286702412533023450475976144286221005980411731519273428206038605736116440044920713013511414766655784676740831817474925577323550664725155996860833305233820406001387831171413605580639512813050121419903768095855281567321716384164499478050515964453268765777521739091752030181328869941956738347098731558275473682603995006043201178704826739465839180018759247956325564392128984675586008861280022898139449938457189927821843577384593607187520241571904443464268642555903431104540679861507118458151430080843952765749896882105706990500381714989214690883517533491535568568648991191593730072300592778259059079276458592494823175456324975325394538655883575314537819621910106995686059621942142255696827910568347549174912083388339182481338211846597471739134201921942679820852521034073317266184977042160093765037587847936074593405337479740646044365352889984158457564994202936746026936345807387758844257853558784525746819050716622288476570297998487443447081104270649611427094568889927923276422906743090745060770166595481212709900663268009496117309047779761300808707300568372858187317442632534923674641969404564220476846140378603943634745755791028536675958082676041136885597409999524644255143956577010424407311411082749051939838718500903774593839582944890514647551156052846573346697456999940701304847261198347780320571567624976543250986495768597801100495864979458527877191389253910508521258282840371024932495477804630959536112698860683569327222788590875473389985549834100450191551176948699832344699918760961912238977492310134694754207606740898116863735977982203090527126162369527968353091282087778151474469748664344397027574354183969728302497638897002785324655878098229057124753885281113663952809090968132705122985479651679623062903183581184096989115747347658517739952980356184137768741893961847820555234479271544785348746058014437101327956733270028978385957815361322728840077561080644221174360896627665901899462909952419830918915379587199634697108403812264048938148836310463665071538451981303549245)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3451281296493970102977662723399888344776770406747558300214473899429457,2931567749578026538715784072787,19064335866923076982772066784750429342697815714151240606804026923399822829246530866780,6277844121228311701100030664726375847777709559647080205917,45610191140888539477471844400694585568541930220115861338936205687412149871,33832327020620519869034866662002288,6277856101157232902511251180667627000546060816951957966449,6277844106978536916317651647124899801321846384662607220343,3451281303726025078494402343929320391878539506709833356666536721305208,421298987369230211552629442426006905660252589222055283502714113659,766340586849113697496289568193821918503937008944991868,3451281304730582062463881975384078540892368092290528229276971955048064,1897368297006411980860368883341080493983633713776507790670750490130297926431198871,3451292826878093910477577338175545500413011589968303078829293663342253,336095398351193232072330926,51428270740466013500037370873579513998856682805128174548995790,28272950397864339933635887184784341915181068566402479794778433094054203133,77655945716954295520655343737953958357096473494378004864896649254439345160009811367843779493885529872,3451287890363441032978045451965083723852674172492170289744262200217367,421300393906014316747343079440629276390561980590086150964332384210,209388625717681017353508154928580749953157142374220831102979251748026938606301347479965657,573444381025829773591813119994762470280598895770579861609713950550547791843466529770750844510859724345343]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1185908259175648341462455881294962745239056213434054299524335824697056498212803409161548751739840931668206352013502510213900419422251311669824643373150843880262921703802628258915616925622797407812622413607726232988619443343161673304066913897137875397948892577903476034613804220294391924052965850889464442054234649239573382389229379057950799893478100421512897864093403427437742415193269837253985582620197813599885825196310736837338609948418320598281533545048615898404140495546786663664866792051926020904904644888451281612384841526108826496937324558182297010872879692357633645137268214530033695356011313040475879979603171775218257265089325414745150711654025723727293326645883191479743788948866858615504572063420028769256789344511933264251592656478720067861820634960329106884781086730497598295837350951918314722161209985786164079977067077658074105477975925860841491694315743343621044440436658713086832881341572046058635730023502154605675301792584876645983697534647462871454940497041005239797272792000060327254524369413546166633513650835617078336553710325688059439512275536781812171978451961519946601592448803073565610172178971866761113018277087749669281436414607360082109987875625072848171853193439280245716584286430582449258528359263283337068690406856876102280709319176570220098211330607047894579179503341708478584329350201840920463654250016382145843555755605424312296579398071586785932314547356654429252294840565617158865216704648501264343688693204468113131210692368326710609426105939511871259554471001761098991191071764595785050715816880843198050928379485973503673909256953135925876039295989300457923639105631681260377181260256146717858694037781247022034382433461218153203075441086149296391546252191772230017551394459243558695620780602648704374343853068463603024717733606006096861086278143507095163628968044064164656314364789664129972284271872408846485489974228100260943942740720236976857705392530192660776118648966518626680156536353791544486680655569502845108496705575482444606219553575067785013629921943951234980033663390570587777841402797942799759931031229663074761952906329766980111279029057157090934345118551104121873157863690352925851147249171251272657104593315218699159479716879499969200142898266073961609533836155839600682632342106663615982419934810135365006904026140959149242417342553222566332557955864925126063490462059166571881418557838960631891370094854667835586173402729734062007021976331535377381282781312565579133559343732757784463266512465285487921324724765342343078046417771656023750355605110084784670949229716087765183742904819057339820223714928251951091739972557230902884761734234937616257774413056289745587255666915339458137004746221816695309545263318479163698429635047494121987407982544272423340805303582619261201677955320043449760622149234959351949480284714912757901693871355137899539470622052)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [766338391965153432167682155120247200170906325370196204,156175039421833846642868771100675590771087986376800604496359636706312906988671810816364784,6277844121228311701100030664696685838573793881745471230194,3451281305935859155432758402743525661105243995801352796460108835901684,3451281305935859167416707791655649630896911067371840170422417402810613,421298986976911353090961894686269661180447787470038388252496285948,203120789191195313951985917,766338391965153432167682204660818362158795275654582527,421298986461992851359978625885139328386302112294085216091235078400,51428099008177620569620870266417994086631465255024372585779457,766338392991004046847707396425226244024911071277928707,231611567637495802066515892236392094636103443428694013051862636881229734924548,15543189212409861267502847585559243025779819383155076611844777991416372166890462564613,766338392991004046847707396425226244024911071277928711,231611788803457779954191219700823185898525873376312841695600913186095436321037,93547166987933768575156387338324341799770538299662,28272896380878603083593028741368367359281731732705536003378612699042599193,766338391965153432167681758966136444833457436728676634,421299791304130985470952813959914461372315952985714968501177733423,93547166987933768575156520321049997194105380065647,421298986388424084836140463717849349800196730464516684764393951605,421298986388424084836140480054059470459633439748675877761847316858,3451281304529616619450875999528383370807334532334535083363092390662553,93547166987933768575156387338914691679716809560474,51428098993211843803352424384011686897514621830729981108179355,421298987491937621204050486442374730192240695865655479488989811100,63078596081272346851938329773035088808865033020764858413306269,3723869935610143257401710399903,51428099032131632539295175172153107495083064983686711515992480,3451281305533781257612167897577586799691109676627547762247942835982753,83767923401106846649541091712171540450055071449064761073783202,6277853108003931333715887133535966045533224717840685126052,766338394552056210744851016383501407534110802034217381,6277853108003217709869534153595436902548499970272493752742,51428099074042384242214812706020808165528517307427920108507559,51428099032135287631449549888902740475356426102900058095538600,51428099074043845743852143608939011850361233590447576041050538,421299389569790549579780175747784607224056645271860584206304203179,34092880057020468810157,51428197180680051937372169669027879186884181435412696269771183,421299389569790549578308310229133969093983744615190158993573990845,421298987271252265315438611902044365951199065957153097773839471039,421298986388424084836140480054058902552163328133200396453902307778,421298986952391424437063060537875599808150930259731658031332348357,6277844119766810063769127746968413502272603014301091811796,1372160081785537544055884795806690055082455,51428098993211843803352424384093133506608610409063470567707098,51428098924368174418474206945788593025122410057243716853092840,231611567152157516460794106420912349016562183861720307612706886634228656394751]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 67366237311621999650597863185931509003806578732999138252805618714207668044047820815494662706044527399167548818520219601791103585146209871230961340059460795367814627341433768240920042207746357734484344939919819192306940437308351272948566236592629510281557004251526957258108887922466131356776454401688375192731759662616400970640724722797713017839608810746225338585234877500121841392495177097742834823301884658180699356905120282118180652807414102649706139009289675491218184215145993187922676643515020462231338977426202594881756267086462695751715995905789552513681113335280319279809156535707155226187483730652957424597202824282597975073762220044811210733533253289273019522228038878669106386800238017244665317883735493819146557697750320285370566343794126346529372986342877662865256028437706604824843908937643824937972800558042050288472505704867098705398191815816368072409784600592841104204282078451422790689469652922047746325835241747920235163239953205257078148542163627450067289547388750333743995656365931773094291115127634492045089113862975493233515951045817680930952253721970731016642158432350576436834368848070933271794507206479598122905234036806892004803725738933033355500726052244985898650504183307659345020845102261745248545102913520276418717135467508331745122192920858388930092766338935236628106457189725608076473513161456729751347039951783639013813845614910927019804160935162622219126670173611260776597424326833258232015033113790391772200162137905504589364426539842452160847055579265523804802464092725111576344474224734179996882198473944436015552744920156996888011390924313808080627954311394929291776954984895305497614953276736383083199265687121787296924332202115627724408203260534172438571593336293212925817252461398972142897252805341568094827284011257780623777649782989157325714097929684850966651485567296754341021464850029534557949650783427635072026924631382251418896977319723953776028832579328509310552369114634105789930039463729297909662428387787584843873761223857924290906124790559850857666003724859549196556950947891800367171940753507244495863319306824734363177160322423450922378980569807926109829035678255528520889025021925919438252097739928710733984276321330507732117165753913918186720076703983824106145615387444965471252304806914573089546524916638931772679687835421569882700667565434077929284576271376090831828798225054294696863104317303095814733876043988143469883865022718576731961759327551241667245426492066472596921145809476603280084211116375805017916795168687872849595697374588454225328723939783379244250271213384262650747681022878674718746872773357764944610247787909284074796756299342529746702575356576317842484289175492830286938895330912667657588665482655837718932992558387714000104506090439572910554038901025681040160826158741251898169885837201334393700772571834048602165533818589406899068475471499261003141355671547625525082898398322296886350853963893835457256818975261741097143686697780397026149147662648399518986081461052592636567102683940153688398832)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3451284599355454435991911101674791820980828701037628054687293329297998,766338391965153432167681996592594662787200487294685957,3451281303726024997678111546036329629783842583617166498218981666509795,421298986854311709821646173634842861979329464171126438554606949363,9915758808063438965861001997524444499377857027738844134069039191031048438330285069396688316852257442576990163646332055944516234794891264345082778623]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 22069291984788750477993068292410124801837751194121865220706921324913381049265987583349700184920783238193889397901331852190713843635441615813763724747521004555637134467101994084193558141836042071617696274163981772177832443882723644590662913446860998250654543742727831575194457343613365559058138190385214589824483749995425016269740486124701087911203068251022476557077765912945855978985462678963560452722155574599356319059719832464481938646061577658487029627082595556183831637823026365083879032815481222212707493302042362054655834431459301102588723358716296029153531172616255149102223224387563242179508774265601173942390454262343655032135378406486463197999392389752377809416273101145602776811326240251381544723879206470392353260982830439294936689816215727646055923023516122106738079451644110281024122316479468338314421307004797277213711706401591356219248354355417710652811026133968219091703934883708257244380306001729908071209687955917735503406631348430856012140479572206819118310659084875458625164304216725868755394141703118672156029460974707960065232404243457083335491788014558478628979773752244062248145109917434258091292508346928388055973449770297124041488993921758083768013242464570685466288917902567753274490056420864894093970429316806372887524011242605492559198074146593361473626755910906443262281315197315641379916108627112867946882500174790205532307645428297597508218267218560015132549909985943448147792419345667543935273868608620942878950206090823704091266670283874753178778033136156274188002029677575455940245071745417015394309505841786383236111773143610236752364046702810949834379466585640707728832332620130125466992190243236726960873296783683844758736849410434174022207085334681440896949926250172003358492694104224284837289352815842272444439413246297822001370516477923033593255059231255624216385670823836578884275506885520981006513792507108183566349063239431707298675908692436531673015759770282353070645391180501704579365740713835612485824728778271342994056698401108467034738757617827856049907329186887915128332890960704704141796822109356222062083555711440404090331493020309292833258557465848712168667168773281862534159373543011749426550222055426825414137806543617335940388277004343300381876019197686884174676470923543310834176160464494469503751270090810250576405773656666749491615576574262968590111963430842533358626622816786640366384495958727370223033872684184694321478745724144935228588839275845098027935912210066764077930846292460851896623012171008273810100620383289673747651137146441959136379575917268278151759853387981085523427869289145630619145976258865834417897521592341866557393096112115949654553837992012573621733034928249763609620200046129222529956143337442576821615131248514959167200523418563939033517252501410667103449648140)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [231611567152157516460793968728823743518537459349347647080102890033359331578907,6277844106978536916317648644932036097648956556121341875468,93547166987933768575156387338324341799770269799777,93547166987933768575156387338324341799771343607138,766338391965153432167681125075553008023726846651454819,3855693672388929914722219297580814746585030871130325326129994786100580,516739859097783065411078797500703447551937749366094828646345332069,467374722378146884146429722023984555024934526473570475123569120617,766338393347815970024197366666827260316839371374253473,6277844106978536916317648888429890064926115107679480239569,6277844121593687110432756394277254742667596035010268681711,925102350499723664846976143911944618223298850304686312554574044327375813748306084930382938179393070880255]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 3063642101492523832041926710574848630803054134267623976935880084222865630248677744567810529107615644798416962340943477700264937864866849944469160317086590660247139431742737818194479409338857916609040619529451376065274668142176601314738361012976021488874027788195605973374030281763578978670251842573480807179079114022034651714585532843841315840296017787132674795369009509277876734797384035306308062840261911187352806733234195076067196142180377528539952083546252106234469114240196892226344719112435434660652602085545777885085282459927070053824452966455888114629208531381583367044546230099984251818149882474182205603441093204162669576712043210408540440728669759234211541967322815706158632157043758515784722718580846665684545968967086507171423906092108980998440246547397481501526909124683365097338564329569874189600709173886506266467490337170736803610034222127070835864109342862794075540314477501250339797515726703068441400296060727553322132838938922485897419692926962603354928811219022886703971822200025552426865864381646972854673162585799875776326592815831779951277576229044805853144789196914814548796775337178011912474184566629381596515626924990953472996882947999567582151824846885554772355174727862419844924232793198229565782832120938506638047469641350507507373034733848410575361385474229796044637970189241242788918201651355600569359129098228254671264458148548346226060061460254929845939539729584026570264149106290190572448975010956448775891122528275656100840548657460917539474789365963941004791983124542151594351791907955173292474047765529459306890418742444415603918914980930981125766726836551381410431420754457650438616513458275025787171572910637646806054842068891949845808079319276050215393183433191237636431591743792649703413140225589089951426774108999472108253191371289813981405191790589855398123768845453167210400044992884188639628692205745577139377175496865457095001646700735932133354435509054574748559658879735208987923342645634342521042075734867656268056539959798585475681821778692372606167003881752797977412978125858054070489927859303254365888491172435522539950648656082526228593076936340819231263685916394367255810993178794380250214376726506290433247505033131931886228325461394853527321720026015576767938496466075292571980203764732672372244500996174188058250984952500640367326544158733598956932625917861760896337149911865519600502990661300283969611385536651996366014290653456450550440158941596932525891555607005729709862331913790107246162575099011043861020942216962380873703825513627496741869976616881088583787536684155475567974554220769318485895506217925830449447885021165851669025905672275419965971254581354038570136413109338388794714175257546183816360431558648016844609866276631179144513888021557675873346237311502479509871234759074705634752076826195760813899430042937)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [93547166987933768575156387338324341817366482441894]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 167 s35 22016 (Replay.Compact.unpack 167 22016 10884265093697741307235045194849485748970423938765463761343853827861162601042238584598154749749463585788729421861051725104958434168466435238091380395948900718083409077383373001963326157509246908560519930194979568550860517536829496832835904084290930609631293287568684694964774286119354946847572774865643741884477566222804309760641009040234532005616693682300118414592120398124231912677238267367350251316651139944595161771079855401349396130909685571121122667140751513404604777063015848091838938746946053344934314638313559289558790450169630897797607016816596115528401281503475258074910795400634570862200656958405675771548228881740579722453937884087832174969554227299829058457322430806915930487946478673232719373789827971541513334514632881106789068734655846763594384334578664939266279861776818936644506147154307766506100975707047825244225238734384821671076592664104162719964390811848213138893)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461812842351555825505864319811901150803674374842848729741918208 := by
  have h := step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))) 22182
  rw [show get s36 22182 = 116244402085899461812842351555825505864319811901150803674374842848729741918208 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit4 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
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
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (116244402085899461812842351555825505864319811901150803674374842848729741918208 : Nat).testBit i → i=29 ∨ i=44 ∨ i=52 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=181 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461812842351555825505864319811901150803674374842848729741918208 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461812842351555825505864319811901150803674374842848729741918208 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461812842351555825505864319811901150803674374842848729741918208 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=52 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=181 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
