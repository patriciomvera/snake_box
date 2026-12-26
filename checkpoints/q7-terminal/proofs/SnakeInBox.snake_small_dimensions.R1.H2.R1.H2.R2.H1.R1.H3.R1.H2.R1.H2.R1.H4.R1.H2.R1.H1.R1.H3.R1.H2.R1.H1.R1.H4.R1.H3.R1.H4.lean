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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 20341837570051)))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 81923079708803) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 13745036271621))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42333143932933) (leaf 81000834017446539126980612)))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 7527046286980775231620))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 98416291111043))) (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46731190509587) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131)))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 120407194837147) (.fork (leaf 120407194820755) (leaf 8043618171440365453450))) (.fork (.fork (leaf 1286173) (leaf 51129237069845)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186389) (leaf 103914654638229)) (.fork (leaf 1302559) (leaf 17044242358287))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 105014166282395)) (.fork (leaf 105014032031887) (leaf 105014031999119)))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 35736342749213) (leaf 53328528793629))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53330676293663) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (leaf 53330676293661)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 8265006124671624773784)) (.fork (leaf 1335331) (leaf 23641983311875))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 23642117529603) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528088969251) (leaf 55528088969221)))) (.fork (.fork (.fork (leaf 99517145063587) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125906229436549) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 30239321546787)))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 26940786647049)))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))) (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 103915728511147))) (.fork (.fork (leaf 103915460059301) (leaf 103915728511141)) (.fork (leaf 130304812916909) (leaf 103915460010125))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 8707655931444491223180) (leaf 1433647))) (.fork (.fork (leaf 26941189349415) (leaf 61026184060971)) (.fork (leaf 61026184060967) (leaf 25841409253391)))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 61026049810447)) (.fork (leaf 91277957943850287122169870) (leaf 131403519221931))) (.fork (.fork (leaf 105015240155303) (leaf 131403384971431)) (.fork (leaf 131404458746027) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 131404458746023) (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 35737416622121)))) (.fork (.fork (.fork (leaf 62125695688745) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 97318524526761) (leaf 97318524526737))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 97318524493969) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 1466419) (leaf 63225878470707)))) (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411))))) (.fork (.fork (.fork (leaf 103916265447589) (.fork (leaf 103915996881045) (leaf 9002839869819446395028))) (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 105015642742935)))) (.fork (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 101717107974313) (leaf 101717107974297))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 32439015923739)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178124557991190806554) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738222026781) (.fork (leaf 68723839311931) (leaf 68723570860061))) (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 139101174472885) (leaf 103915996946589)))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905971869)) (.fork (leaf 9298023808194401632412) (leaf 1564735))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705567)))) (.fork (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (leaf 1581121))))) (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 55530236715013) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 6912811079))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))) (.fork (.fork (.fork (leaf 44535120453701) (.fork (leaf 48933703852103) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 44535388921869) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 112713566560397))))) (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556881) (leaf 123709085524113))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 117112149942421))))) (.fork (.fork (.fork (leaf 119311307415701) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 1761367) (leaf 52232775721031)))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 53332287348761) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 103972048137830297584173128) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 1794139) (leaf 52233044189259)))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 1810525) (leaf 53332555816989))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718605909) (.fork (leaf 51133398294557) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 8265136760400524181660) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (leaf 140202699579551))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265145767599913156766) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (.fork (leaf 53332690018385) (leaf 70925010329689)) (.fork (leaf 53332555800657) (leaf 106390194929471084095537184)))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025179345) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397715736690848) (leaf 63229100073059)) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (leaf 133606032564387) (.fork (leaf 8634112179769926238370) (leaf 59930162274341))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)))) (.fork (.fork (.fork (leaf 128108474179749) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 108203214782563847118798886))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 127008828350631) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 136904835916005))))) (.fork (.fork (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 136904835670185) (leaf 8855486620552901755048))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 68727060930637))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 130307900350637)) (.fork (leaf 139104396091621) (leaf 132507057823917))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 132507192058031) (leaf 140203907735727))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773485287) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946257)))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332435) (leaf 8255332403))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315699) (leaf 16309313715))))) (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733)))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 140204444672243)))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905641238713) (leaf 136904835801273))) (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))) (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696187) (leaf 67627683504187))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (leaf 68727329366109)))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 2089087) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 140204310388927))) (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))) (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 70927023743041))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926084087873) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3326221) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3227927)) (.fork (leaf 3408153) (leaf 3424537)))) (.fork (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3490079))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522847) (.fork (leaf 3227943) (leaf 3326247))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3244331) (leaf 3326251)))) (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (leaf 3440955) (.fork (leaf 3506491) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342663) (.fork (leaf 3490121) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3211601)))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3227993) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3375457))))) (.fork (.fork (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3424613) (leaf 3539303)) (.fork (leaf 3457387) (leaf 3309933)))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3539321))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3506557)))) (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))))) (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (leaf 9663807495))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 1105999) (leaf 1695879))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392)))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))))) (.fork (.fork (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 13892714512) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 139647641436176))))) (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 10603847710))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 11274936360) (leaf 13892911144))) (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996)))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 23, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 28 0 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)),⟨(m.upC 59 1 [57, 51, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [57, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [58, 54, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 4 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 50 5 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,81366276542480,81367350284305,151736094461970,81369497767955,310099059052564,327691245096981,327692318838806,362878838411287,433247582588952,59379802542108,332092513292317,340888606314526,464034445496352,94567933251617,94568470122530,499223113076771,499224186818596,27651248165,19596021798,23354118183,27649085480,55572729898,57720213547,62015180844,57720410157,62015377454,62015639599,62013018160,178140481753138,195734815412275,459649822396468,477242008440885,512426380529718,477244156055607,512430675628088,512426378563641,398961164933269543421546555,55572860988,58794086461,63089053758,55033827391,58794152000,63089119297,63089512514,63086891075,34536232497912903700549,178141555494982,204530908565575,178141553659976,169343313154121,239718501879882,459650896138315,486040249208908,450852653797453,21745864783,25503961169,29798928467,21206896725,56109797463,59867893849,64162861147,55570829405,32174977212080062009438,208931102888031,208930563919968,477245766996065,490440443531362,543217001664611,477245765029988,472846644777061,208932176760934,204533591281767,208931637792872,490441517404265,490440978436202,481642737930347,552013629591660,34536448719079703908461,512434434576494,525629111111791,512434432610416,508035312357489,525628572143730,244120844341363,239722258862196,244120305373301,525630184984694,525629646016631,516831405510776,552017925083257,31947657338,33021399163,31410196604,31409672317,31408623742,33021464703,31946543232,31945494657,33020285058,33019236483,26577834116,26576785541,22281818246,66311590023,67385331848,65774129289,65773605002,65772556427,67385397388,66311000205,66310475918,66309427343,67384742032,67383169169,60940718226,56645750931,302267762492004626020765844,274910391472277,266113223659670,274909317206167,274909316681880,257312835670169,556419732115610,547622564827291,547622564303004,547622563254429,556418656276638,538822176313503,538822175264928,538817880297633,279308438048930,266113760596131,279307900653732,279307900129445,279307899080870,560817778692263,547623101763752,547623101239465,547623100190890,560817239724203,543220758712492,543216463745197,279309511921838,274910928015535,274910926442672,279308974526641,279308972953778,270508584964275,270504289996980,560818852565173,560818314645687,218839483159155665702949050,379611858025047785011482812,25962752060549764298613802255945918,35421892403824187412673,295012731564574974149791939,25962752021863400147132925538177220,218841991844292096164040905,23909610725211147210956,2416152782,4026765520,6174249169,10469216466,36780085460,38390698198,40538181848,44833149146,3490025692,4026896606,7248122080,11543089378,37853958372,38390829286,41612054760,45907022058,129757137703147,120959970414828,129756063437037,129756062912750,402469848453359,398071264547056,398071264022769,402469311058162,402469310533875,391704363136410020340699380,31289353326164871090421,394124871286943072905269495,33945864629959086248184,200133935993081,186939257491706,472847183614203,481643276636412,468448598135037,235322603573502,508035851194623,516831944216832,503637265715457,25962752060549764190503219527389443,25962752060549764262585005237047557,110874169606,86178107655,26714110299565811962121,379619974628471217820340491,257527913381994995692802317,3179184782133857213496648732944,111947911442,110876397843,20203726429766389912307142815322393,295012141304800008190693658,461828554846805744978694428,473913975381508598435877149,2476177510334555939557612818718,494455678061052546466844960,2297839181240535331792960917793,295012731600610359648588067,2060145022143449308805405741348,2139382855178826834701491671333,116241895718,116243075367,301056917940763964056211753,36750364204313750999339,461828554846805749273661741,295010370147117758516138287,278084965896596592349352241,33650536567599694778674,31288614639056880046388,113023684918,102284235063,110874038584,2436495720376259463441191375161,297423793991242605182685498,309521760167592166357209403,28042366043830084112701,301057360662582140735721791,30550979072081988686146,102284431683,3773395991840173693419877044548,696981374102783336584288512231770890441029,113021522246,110337495367,3119763651097492908273139454280,696979375635865440794415236090395668844873,478750269027835068952154442,102285480268,295004909280271238586569038,301050571450086497807700303,308304126367774272855937360,2525627403204806843238224007505,113022505298,2535609513438380717716632736083,37783417958417406103893,309521760131528172886528342,20771653705709708188292620749050202,67797605706495997883648211980384342366,3070244840157428127491185906015,2535602259293131225968621687136,2535609513438380735319826698593,309522645683402684265075042,1881890119114936044387171766627,170161387157184808187556202357419348331,111948763500,301056475002715806500065646,309522645665370692764242289,20771653702081897369456455469699448,25475914766627096899847914416869753,37783526058004213338491,111950074242,3783299521305122734857978089861,2535602259293131203978389131654,20771653668229170118764887961440647,284130628156466261864092040,114095001993,2357267556681259363553881133450,1881880445346907620353327534475,309522645665377284733538700,34536232493505190302098,297430878405763610013012371,2466273982050450724810612576663,37634654943360616010138,1733320387077744297390018793883,114094805404,309521760131528172617109918,696981374102783336584288512231770889916832,37192671561568915329442,37192960000856571285925,37488324078818037895594,307100217846256132972482988,3109780340941191454815375233453,37783526084399740719534,20203696709534483516373652621889968,86177976753,2050233034920795848607724900787,301058836456188620449812917,2357267557714295065874019062198,250274653576205597506572729,70456386216624323759461067773664432573,309521760131547963826409918,111946928575,86177124800,2535602259293131199580342620609,115170382281,3179184777706134175467579642315,2773248033166826051060619678156,2436495720376259463445487063501,461828554846790351815905743,24177890131257704209623073411109330,30992789678531565876414272769593811,30830530399284500837729454481379796,30830520495764186554687255288386005,479948568225676996370371031,301058541254246842370396634,309515561052550556100366814,4288379048182891887777912721887,138852469001444680599445800671694418525765157949927,70452816175774495827795735522111001066,297423793991242607867564524,479958604479581744309408238,70457359891139638563532955323616924145,250275687007998150288773618,110873776627,696982703574227489305465605738508566008308,308312981777792938081489397,22716853402797709424417319644860919,22717170333583424789525594194350584,3783299521304960605267365433850,114097164795,115168154108,3119720129029576518541408604670,2535602259293131190784249074175]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3840149600083907798657028354551685335743429543197828305045079072535022636339696775933031607339142545732644291320993320891704961252008527837337766798426041982558222167244900267572104302735644014042562093579839394386199614210257158149055306118333987887839541918109411944751567199471228692922917950159709651163027382098492864566025357818069806253236010195872568750777915830807532311049225751409818950323887591750332239199440949290765617303553290326114166449639671522829206319355944781231845532758822684993232555359667795562112841386219461997707698662935481530633460225483373239532113882701037891291530384267115125389372368620351010294004954544598979900392519619625502424515295384071248246592718094688753572683680929568599686218960196674100045348228440826009106761271725327628879153407528184448010158903757837127310801662103679434082978209766495635123638619414687688910528065017107867343456930079117615731754795993910595357843661639292834800385251528030632776968422156049203745953304485402618078639819825527048054337805959381318822943759331131856963199832245179043086325019003335922143403350352619724421852273420948369562546926917835747032934170919077578568422333869290360347431798310753749142004586837222505914090282318977144072222780364359630562455520401767732470681889684408960520072936722026362990901554130585016982663292802283534859690499178861255255576370038808767745702276770250640814285265026893973004966255200359699101970566437177804541301267934530016841662838890495124333272630595827081386784052472351284439578189517357497631074109032208876208200725454863089232875028646062912887662309048458221642220521952324378668736890014770989344263170444520760766456961407974114235686460661750261730681355057179847483638114317531264525431240532932755791289134097498795149285624741090357190735333597553652400965673679090878658731021205818992840965616837479182423793983423473249635110719952483772896924500911338849296044761607426728206681180904622872067996090908987246536787120724949278412743501151975902065047860489021572582662410030083684493054612190089595450303523302094525503477940919177627441058280378845730711235951911627517710859767452121890375055495076997068487730575387468633322563459670084113729596222283982618184101693675314264616440459400587835762068357375175072786705924462901927416036399379110271684943366815521005426437402191238313198110724085068635184766038251934726707140226140700905967559928711730390055589550407162334491573863964633369847863132756075297938607828165141903037816642757710829371045245901653744015196614966559467607073793802578834765360635669755946910495044427847111923931876584330066504384362775466131530720632827178918484309633721291690627526285272078306799286506748736439800052989343524308306481750316597194870147371686155747994732827224072165577898508668807266039943984356765783944979157768616495608854015975235144404585159219586055056722270580740348603008939474624703305424845303995941015308171450040989994467567472636806432929078796293888290586171401308009203463800460610439792663463825079791718648484860636791963667871374112585743596550228664226242671257025164556418458915154028416377781317793697333522445569538575523512880850752851020013630714509442035548086755344125740255440217613794269753135296528417946099416542600676590858449818779253061481888038909177996969090528662929348158828965315468143028336747916756183293380243566707906631778151007639041748010961510040160348186033028661269175814187677205017118723345798447646570872636459666876005009003984880775330414531077118552589925333806003404331143006949438204229076965622919309426906876738327036617023176242638418100954234163684253281259882384352127457826199953207385611529295734368658268709760934515026256085870426035143134157156754762033743314554879381181201621877508501717813738629843545290201773999244621119878000769249151806171376143839241373060976623147873266712160461937999282626360954332399482093445770560077905811721018191600202318683182555479853857749390206201876972507106783192932934722590142090300889119004562898068297605714530233890334146152761845795283366744700809561603566358179614317675717256304141046314571870395240082382567509416835652133058345483128203165001422131087560051745332478846113590647097109744260738768263067178369026)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [195868859424670205243167232,27585315141253940271372237661835778,116242878980,3763492480676610742045980365317,297422908529501671078990342,84566512136,22068380834827200363113491885986313,3783299521305122741453168022028,102283252237,30551285380639331062286,2436495720376259463445486866959,23041728506161468258095874416710161,85080734083956028483959120700346536467,3367345621852282965716307153428,25962752021863695313052498836361749,301050571432061101766021655,2436488466673677724694029636123,253892933046530587658666959617190629916,102821302814,3783299521305122770042350047799,301049685988345562901713491,3763492480381408725488492253916,2466271570988042082564615312093,32027223089113253712607,25962752021863695313034906650448634,3763492480381300654490599133947,3763492480381300654491941311228,113021064093,86177518494,6277856101523411155006671629337502283214110263747705476006,3763492480381408776077034001328,51428197183679784181814653987532184872745248067847310067799025,37782660986402049463286,36749337333016075899897,3109852885197285618142229107706,91354825628438337397959188293112246127314317022207]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5856402825536775036786471456771521616297940630743498656996664884153519656077146598030163530810480650471259020895343220743109990210362228691482736464912474654398058813543120669857164546404164832384623228855815020630193001484219501697471997730069718028196527977050087974760176956391720669657075458618258435068585771049767739262905662757922671583243144279338552938737122712301576782729770082507282106821468083175191403336337259254265346441386464833668192555888944754932528943428229543494923837113360360437103505080322746904836395201794676477998615723121693041518222147854158478866043263019808519466069924899533591905069345556286601303634082115450947127956488414236633845446840907833669586672048713598640645760494929728300705228066262222286541389923882382303677923790453949430358475392832729476110374339962167565878526609024934985088557135251206225045216723146274073897440373914612539705893715760919461933869236657214712770559946117188942740583440018811161963870600502607528803444041644896810483728557772920501875275974629918911226257073288865474050659664518242287175989480097833783594972665390855316940419580132005359647089802203707719093976459924408278818846739960265359991510364977142401265506882518501490808551750613756257184122198098843896504389067803928560858581252598632787200158846630607308163457229355521929965829023893960484194423375486507730083042262322011309608448926849966603433744757854050667688391320201166491737664655998219024222865897704135766502733954210934810429217985921739891973069608566566457065445047292216859949693918794586829041182436842680177282256260941816491062257062537751986521413958123797852157464371552154448624473068745064159045483980737691366690816037944853879381438999955803635771456937527784878451178580482223468099337926732117885154455110889823598279746659589718535822245622144242003763380082567445466726519538205779355234249858899405912653504406436625199211717018785310147947055475610562234696802680434558924354761608350498787724322790396360147788761080750147416115447149959857797501285680131780636439514258539319817792458011920505887126298722687305944441048767267977022112953696434491691320554610089955673230039061085279979921156739494220895729847667323434475889513203627007584144299207150139300536328052652872659069717031392205203187533554505311723358948070144086373495849143867172254945461587714042886252529086621032635257465278214818388484198215549394258208478764863648427968022900334458356197694551466648196923964642046957868765265666908080433058856943782817287203296122046577048018802083813253023199405558517501608015359405246371287160593812129531693126681328813285150270442365682941919957981930332084031794007157969009636252046954062142371789045243114489053114138261422522288472929840549343973503029350835062512308462259038510643435494999062994429312254465287100322092472784838728466815498746508757129966193942025087138682108375806069510261171694466064842823700657782960820960942571579234210538075073873468525926634950516105036594)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [114094019645,309522350517430315079472190,113020539967,110873252929,23041411592298500866392150830879811,109799773252,461828554846790343225611334,2416716485041508486718147040327,696967412583903376551116235834102146798666,3080149569840360739476367479884,388084079850297972158829645,3644777174263631538332431291470,34831632655246777521232,696981373615926283982748220930853237167186,696981374102783355927101626065837685216340,83086648750900355681845256572353123414,301057360662648111433389143,3783299521305122770042350179419,361484464525216039005656158,70456386216624325530816945786311742559,3179184780067605682467221541985,30992789678531565876407676504609890,379620269776376397172642916,26043881735241000870702729293337707,304674690433802035743036524,116241962093,23909826915584906826864,295011108088938300936131697,33649779844097590301811,35420667275173707650165,23909718829193849738359,696981373615926245292694270235690526577784,33059484033738884519034,23041728536384761322409794609124475,32321614270791040504958,3783299521305050712447506158719,696981373615698460698393135481845781009537,2436488466673677744489534002306,37191554706249824998532,3773395996563116707419159270536,301058836672403184003355785,32026394321216353145995,37486702611429177889933,470287197922664710911759503,459410703171527897864082577,25962752021863695313052498836493460,85080896402675740690495679971961869462,51428123567027524661422685691029478258579273272048150704460953,421300193063314649162563496772222693404954682194914247249075541147,421299188506354634426544357900692848844367701075338822597311632540,6277847121326288364840911298072072202586376983954984965277,51428123567026429025827417429131269907758602683487832595403934,421299188506309727960700740386269463957494285326663497452952130719,421299188113987879632504577964167658794002286243982861462024393888,51428123576011376341149341403375421301090243251731714053936289,421299188113945970341678874791977851581601805397143958837774947490,421299188604413393664281107575697773299449346535904830146644710565,6277847119135150946104483451923621739425584872546385171622,51428123567027525731874790768116124351311814984609973700301992,3763492480381408751883483223210,188758245818256041771140290495912907948,30108185147923100734637,32174472685761461818542,34535655966782998516911,33945143970446965806256,34535655962384952005809,29517817271173190390962,31583672463447323907251,36750039967126250624180,355432160788891122726409397,360275537912893099765470390,336094069753274360757032119,336094070185633119124133048,355439244482743809409619129,423142632912737698656752826,423138205676134613663028411,406213243949297436000261310,324003336069786156507731135,297422908529495076428682432,279289906697023172663088322,297423793973223807016080580,3763491271455481050856539722949,493256788495342665231176902,493257378863210619048629447,4278463445251997265129083442376,115168220363,4248735956100614165207198209229,113023030478,475123491568991181428036816,106578023633,106578547922,106580186323,489630601404366731524510933,109798921430,109798986967,109799904472,51428123579000512118885466626219044899876297856622992636679385,51428123579000512118885466626219044890204891299705959239029978,51428123579000512118885466626219044873279929825101150793143515,51428123579000512118885466626219044909547704413540026034328796,51428123579000512118885466626219044791072088593521241020011741,51428123579000512118885466626219044882951336382018184190792926,51428123579000512118885466626219044885369188021247442540205279,421300193063296682556222110710784863029794568500535798065605285090,421299188359172195277909742601986415790076071098606429082055611620,30255578934535570724069,34682797512225863111910,4863953572553266409,6277847100133890170006827803663744609459278789288649463020,37783417951811477476590,32470161148247404025072,423138205676125801732084977,2416677798529620899475105158387,421299188261038598385369328464913793349419306284959196282744640756,231611678348529950739094140911788615423648461337802865559417553740658335716597,421299187255679617209925173271738166501705102163355069707577103609,24795342688717003560190,51428123567026429025827417429131269947653154730770595360707842,421299187819646956810847503305735722223091736362253181944838657285,19554600181095744058267587171194120,2525695107773648276458404779273,34240472021809630516491,308312981777792936201655564,3179136414621700494063995327757,3763492480381300689674971223310,270825064199759061132023056,302267467019820483630142738,32174472685761461916947,664272391165903886098524722651838063973653,27156778182317086840087,35569592490168375711001,94230648090,51428123444296828272695942673669729618124300700118118589961502,2436525944407211570107343934751,2436488466673677744489534297376,696981374102476294813105850433238800831779,51428123567030448913555414162197516853262993731836177613231397,411048357058066173695497511,290175256011325970941252905,231611678321573300906772512327084306214482400671967461523529422715831014298925,696981374102783355927101626065837685740846,257527913490109977001727280,3763492480676610673863373526321,279289906678997778231399731,421299188113987880728630805962344847446765910781195126203973801268,27585225980556892053241344731944247,3109858921414632362678089487672,357857391305911442713318714,4040787420632753455921579234620,309522645611320897482626367,421299188334685194986695404776451451645237900485143873040505804097,45677323562231731524274072920384882694458347558213,22068380863841420033864592078935366,37045314008291889780040,295012731672674566862411081,2416724951802412899960487548234,231611678213733514439429602369231744630097259698674899127109748223861783958882,6277847121326288364840911298072072202586376983954984965476,34831632655242214118758,25962752096817538851017280992875883,231611678132822401614776656514135788029983737443058443496132736426397722908012,696982703574217583366856150860193460917617,2357267556533577324573147829618,914746799889189085788320324952080806712691,309522645467163914541176183,3109856503562993133419739551097,272040040677724198036313466,35420775183421598569852,290167877673881098922628478,168822178809387606603971444087015478656,231611678213733514439429602378000888274888752611337648366499866904769621562753,3836152894397205858900489783390719197829010818,30992789678531565876414268742538627,290175255524937218701301124,34481304692310739782954165007095175,301058541308287839143499145,301050571432054504695731595,3451282953449383318996870304865438308282125405565838332000392069420430,3451282953449383319009293202598111874788600074545014101472138668971410,34093618750726335108500,207960034568794951560598933,2436487257009826217531498337687,3892234614885201898028365321625,421299188604440318908811839439268138041774577530612146720711021980,3793161928547610526922280998302,461828407020607583086941599,25962752060549764298607203038565792,421299188604392428423159780412444439855632455397152736310230685093,3773395991840137655824617051558,3423140386208716202,304682365954746121257391532,309521759915285021760066990,25962742176372263129399068762052016,421299188261113437499845952816722058250180747389630963331162346929,51428123599958080668816185718142797285146540528794168770598323,309521759573011450078991796,421299188334649267987937306382115441459961183903654057383411226037,304676020545159103629890999,23909772878988867474872,51428123516133653010833293143497352448855012055241626141758905,696982703330798934589699265315005591983546,3451282953449383283079006065821168190508366956730466840936193893242301,3763492480381408725489834431934,421299188334649276757080951173607948335867856934582053928346490303,3451282953449383286085315067626196384955090005528948376173118307079616,2822654423304230979103673423297,309521760167585557207356866,421299188677952214384722445613645097158847296210852214175043589573,421299188506354634426678162371884032583216915384974712766347515334,85080895838114635599865756829499790792,33059303711606328694218,83086161844304760256977487909752542671,301049538378364176206337488,4485987698708026835,696941492232277942986023552320022304396757,36749337333015270102486,421299187255679617209925107932871419716160951184245163374010078680,3763492480381156539303864473049,308303093296051953671116250,309521760131583148199024093,28272909954657347928665724118468512698901608115040356449960110154281031134,309521760131563356989199840,36306507388855183971810,28272909934906070103611300162527448157372020731443661818491947104506648036,421299188604284673734227211177271734990038550276770134904007464428,51428123608921468961692211766340608647039821329282034796762605,244588336937372382973137612716209870318,421300393930582135886849360201186527238902106148151504202936260079,388084079850313365321618930,421299188334673223461408618017922715711851913231859116383063152115,3451282953449383271106384652806411484583939263443704872589981589083637,51428123608934622610248995967602095608211001106337547529655799,2228552017807249618943145874936,51428123576005894594955755043284423563488607461224645386999290,615300976753017211059428764651775691265532,2079970197102013431823213237758,301056917976823518943516159]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 188547458767748242355141752132715398350371119201887587803072079388679407702190096272063178691439408418194710307839246469763234686056999710467891420165230266442156702198344934951278500823282557628733892084190740899103152044501657600770572660512491423468079660502360906454668134265792304089965863827090627301639466563682182192298623809471072065839515030996507572469234920728436130895249255630864380707560059552332090143549885667065410745539356832975578134496475183079185046243740398018155889741495673526463124421902409366518809686334546395691557982136115160797880748330129461034722937638464311713378172008287752205847012954556415765368725381979963305091401048282742799969011589648264624427764606780451682386273903652729129624454192299453791689480464457121724107482902081651694888450811602339101402974909348688047320370000581357358299479984186691694661974069913210804329496407281046177650511589410400444867304693003504831121497399025366809937628627359121242528034134527562445932213084513305597988450051217763538107375007046635447676427228581746503700188292556537900919980124823853764952383833562159997701699880428711826689775195326365922334974483113205541953813085089392804404144799128932732966242304081189292711790680774844729398134150036730367159620428061124831249944118967856428047499060254502079158327607038243056550715321880373276328737977362925597275516634582970856990614285782792355029416777371985729441083124719957694318953456616300873316936616172430701973885234398393730480978853329746371379837619318346544294343296632992541010950534138185097105108853921636522614345527503111108978229664181323677566665423059879626002595108913223218964104787076773711314794852196183378264226786594340168203046748975748746378511444578632581521139248918597453146272821480889885181409666570101854252977123838032078591535804576928607266982166416420599501120443646089015855474573459407422968813509443362518712787763870639488618588407782714908703525057636634950662421651833437822965858617521752590661289227168544058903395062702981302356824619043321166724762439917927486710207694792378253891485971037728925889385745837968066374816986882675286978241987787135357993651693011865366609900459296279495384061899175560673585945494490388771702514293574721445273054684419867074168631721795605774163207110234179572850915706782942265198113146018796162557523862314889143364693143919213328689490727861977801802421660807026832695173081446721264945507950812732515195574972546223756634595298792631627856911134637808373958114435900607033761816140684664959724638470559575496666866884215394753645688948570116074604100269272751025285135602151143500721503033944256660886743140568747509547190267469559311087270209526337911414299448311691676423989746046604709273482683009522532152268158452446362988471211157374186064763702566933071747229014668615812437418890029270455316904634664423159449161790788945775198049419057083364577393490517393049294946534024616746963700204500742841084908302295741320231812528433562752649183452253875093332131432882921903289859778936038470861355767018991635759241638332958470542697596410796209370884159800657840849900389287702398274340399752690331032876699512169220416444453997481735936043786225340725475085508750289028195578733008373889169530113815875636724510111992997482517098189843018871896150074915991501940623811547255618788224544230098905149757485968624493456760034593870416856196626435629803272832060318387366173475906823188895491697992712676426625985563338807973422126084342724218511360558381802345381332257493434773769870673863061693053762175486597845679728944041585870902358347587439290292488874096929275400756553987983655211672261401959491587271864069809151740081239004512370802628683268313575246276300330123460377026678527520757461241380039550525242477991587568269131178699136082461218821223843555687005565963153625668327303744851185396291854997835484336)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [26714002272539253151233,170161387176995477069626962895728023045,257528356446190115056555535,33797732162838648165908,357850307612056555664676374,3723878398533872664338930374168,3367337155682124784364033807898,22717170344465970757331703403484700,3451291181574600016216357235129189900104170667544265611869814977893918,25962752021863400147132925269546527,25962128094038823589387852846208544,4728307938215592944715457995365783331179533858,231611678321568363790523322993674030407235884629918778782835625891218422928931,281709381649664939238495781,2535602259293131190783443768870,256314707251099346485909031,33060384707474399073833,30831481242412103922122629107848746,13630789516704225927292148277974573,3644650234838800546445638768175,3763492480380742148762907874864,243021246520722781740602930,2931567749578026543114636858934,37634654943364911502903,5709682301696517132684382637595283649372755528,35422018535405181605450,51428123573016758371204725849828337159375629615273349353477709,421299188334688189239289940059279269178458406919709576491223127630,680645826161727554313344410589044968658511,3927605124642084432,51428123576011741850363145320288711092064470891825493042959954,51652612997558112589395,37783417916627104863828,37783417958408547636821,421299187255679617209925107926889488086936756722769552657722807894,295004614078322860752016983,6277847108903033814798321202896338320631347612455718000216,51428123573012373866292733805850102116408401978015880022234713,279289021235282238562309722,51428123599950772045575936394180420953034930596314028654368351,454574999820965605759784544,2951402603913293970901254084193,51428123614926779323305697932237044966022732958251683867956835,4209143639198070324804252407396,3367348035571725408464978876005,8600633083084024112648552952436328,23041778053986333224013949181924969,28272909931617270651334489032603252342182548984077584259864105476846163562,20608176124192823071773857920718443,85080734143368688331677951454622815852,85080734083947566003203784101304637037,128617809089700860333219428829049656055407378110067,60664682252001687756168255950697324383790985523155014730847869,295005056854243619468121726,3451282950033879701513071859224379698884035533271211458614598631855747,37488323869906533652289,37488324114002409985860,3109858921414614328486222698309,2080014525801965732132583763304575209903942,461847149182795861154797385,28272909901990153267278444795345771400031539238855968747530989797632808789,2139382856949714265776266057559,696982698705854903083654755735878830331736,3070244840157428127491186431833,290167582453918325531875163,28272909920090703397808717372723347157030709839759712647070008377468688230,307104350925728376260302696,29517817271176411780969,10304702164991035156725125017769835,421299188138406029310952385852912940656980183225296796017213839212,10385851542738602978499239236573063,421299992196062091673220719088982070795100573321608167891816847240,309521759915322405422929801,430393531643407235837728651,34536502762275232356236,35420883443539787683729,3451282953047060254824315546955455077120711058032472443270635925182359,374785747035486605189781401,461828554846755158048348059,51428123576006990721183753220473056540624255040853684920424348,2525695107773648283055474546589,3783299521305050719057461843871,960849276335010646989219394831348487276977704111642533,1842265156787323341012868405158,3783298310312817347042902775720,421299188506309732345428659830963524799964140658239040035809564585,23041778062448813961316353404704682,379621450331966117467985835,2436525943521749829174854391724,276871169560024181851690925,309522645737445878182713263,3451282951440391968691902635559855409064357288240591906635314979837872,25962752096817538851017276697384881,270826097595949486737201075,163513705120849009428325977458597369780,3179155757435102593695609919414,35420883496316345817018,275666374730075200696227771,20203696714369596246749858442811326,2832519253416520878227651762112,309522645665377289028507585,421299188653489155682580043974264686508673557016746688563188242372,3451282948627882472572416975402745495387392812896771464386861027203018,51428123561030983309633184942641739116076821194603971361019858,421299188334565458541786159718793676204369549762533430209979258835,297422760703314519340652501,2466199027616472814692344633302,28272909944781105654161336741237371651732197133336829408529002919342544895]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22966776809676540373226631024171418292227234518713638068623457750096252507671788608740256487555685318578488641415113968372728760779591229732487788427743663062403197448528313301094970545765181549475519883498492050714504847275002212322098848108619593931132526714389266205087759928625795422130079654050747268473764676005080363263875545779639308380462801515523235285013220003105017540481801053961951908718263649360504889939429950799148990742277876543858555345448905456324409327574370218130050309794084479958470895756630823913753101706816024452503496722855094403786327015427105632965406046037349655668807251460679620627650759205673412313032238902873287457571375622366981552812074005681150748639134521580337663668313751246184428197559281198050954282290610483314693369965593759372810998011641295115309365331713406706641172724457747441666079475681832207499867785694804124236957771413454779107247964331820214224704428570802558228566416198008634425798406112478407406243361511352481263422613188471192839543903287912149608882990616413562541876614119372386962749947808091074465013381698440962095156131759051157973625978935215970925593683081043871071848397953349604799070620437737765170281885199334104643479239515708475681028528123112036556590471474044324251559513458267549895741366361592532954876133494015052530547197021045830579087366312928588685581198028243937430519374615289834922513979843423075269684682604912580598322135966426733832335414661097704681872806669726458850913910864014328885502796256750949812552483753104546635632637048186884527784343229371224486257092270298125371352990722546882794527970201849216646345462337032695779526605300999184675467351095787157359355336549038363347195818376300125279643239977913956906479046178902930667382203099424466011629168713574396827694809999047104821533102585087139997015408676320648927831321105391561488828412026483859224840243998051424171551708949229445052852767335089355252628059912414429205463484075308617372201670237931036813701805184284130469660551937859653522335047791114491333906488647075190731910046124345374711902918588737186876415301647084293223011347084353374521155150670313108394989856452157785058407979336123806371020974040660991921981788675071938648397046260631540479222507656399236900562057415239717077586707727825461521573664780416125115401346622130083757813771251522328502406710282788750277848395681643211205354354188266710424580046674225524617650944606087316390502157022517216698269053611685104980469562159584443782327108704403328012486178061508281804468895386561598259507031774770770356391125401358893162222748407029105164173750777392568965539573539387518409323527954790209280692215025788677062276116465131254184665503404316066689667088030534107776892492971328397574028074471500264118816286972293760592028245533328546916576161248498001142692062974161731618572235659312616550450069532809340901681773813608699863475418199924329409722335251781122453282214457700162086844504804920456291933866086353287900037612352393179148609026576197335709559280029809494795318278059163663733938653742675121405762583774017513929758530446109648052687601392269365832647869110093930238833010867010414216061700557421742788516055192142377491942186598224073719576672792104841888695318985673092610761062026601057050413388392319367021180888945403780307265249630718017728943378097551870559000407399991102)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3451282953449089046937084312053398873571266091667544729202691257833481,3451292827882920550794659105785122209473900012965144301694681923622976,51428123596963097323462237438866162181120269954683498146994242,6277847114383664954789207146318571664868070713960612927556,2436547711122496689609221281862,275666523384999464892766280,1897368297227308313751096777964859772872572345056239972872312880868317511031887964,94229993565,30830500685095895032000235791358132,421299188530856600859320554129674152239529071007982879661169219786,3763492480380958365525756188877,6277847119133545276114641630322132149645328750047245801715,51428123599955156550487928438158655996002158233571497985612023,421299188236557580751107404690476037461393840850221669452402825464,276871169560024183193868537,3451282944208140803806342798483424527742826361248294988375022872991994,51428123576006990765801579165232048955152366085219152571570430,28272909954657347953182672770618032082476644979419295974146662333936474369,3451282953449383283092159714372507208473943468126000751917768459065602,1897362862736171541379599908497145183681783289917181122296084300004675953214232836,3070244840157428127488770414856,307093872184388361979369738,12750672029338674828381880032918604117589355180775533552294873663738422160863725061218065977645332,301050571432061099081242901,24795018356958080571671,301049538324314381729175832,29856974723800339592247008747100442,29856974723799454220641849069541660,3451291181574305657334604573586000524465013333910715929415769035544863,691528879971449522330355999681588249729313,28272909860851936658912903053414858741940773719220271399202467260617857316,3644777174263631538324915099943,3109815400085126236027799640361,421300394028676830894182709697107322241398587505403484753504409900,3451292827280318876985353703321250895761407661307551700519987968907565,3451282951440342883936899252901717569012739496094322672398243401210159,24015403058946036005546125238114634,31569134912627638111127231096989163147820499539048413407217694594720851849879617751775526964400938696262337476851306349140311,34683914569881133914456,3783299521305122741461758974333,231612341010570328590358071495736832034919214046650373577551217858980036385161,17039772999334722879350224727990971728993458570,421299992196014209956712299408467583415959023544682004901016803724,2436534410725430145571917633933,4209143639198070324807473797519,51428221703620860799953700395890222198019327430321553162541456,191031531319292801675958673,270822702007711306288634258,3451292827079255429111463097046727726236615386107575289875712080517523,25962128094038823589385652212341140,3109849250008075445639591139733,2080014525801965701904715870424972638722456,421299590461527091913515698587539248097908957591410549924293417371,57423921826940935391582379048499844027615710709838107843023180120671899093057891000052384697482746764484745795997,671417287510496362027500122382202309894199200775147683788293577119,651671232822641889521640492191514103834406370387544725428110268832,666480773838532743901035214834530258379250993178246944198247750049,646734719150678271395175584643842052319458162790643985838064441762,673062792067817568069655091537507971248884171323333007132560857507,653316737379963095563795461346819765189091340935730048772377549220,15543196571534717266981690285286058774862591461372077853256899786118370299021373938086,5500250419285986197729281002658462450834354128029542347969704716310951,646734719150678271395175584656471016502184719856022147781054339496,231611677580099065109814501822709755584517492008038470946292370934243866581417,175073322412816432755961533038367760104816298905114042320339576573661301284793990254893482,231611677580099065109814501827094795768848785566290013173467740160357833054635,2773165830933891100104580143532,1897362862736171541379600913918989564033838858570588108385530811913147944276269485,15543196571534717266981690888034944940983665284916284601083160723019089239991040285134,295009779797226828402891216,7871860692816410349181344439332033510391346989517192084210824749928559342684635175200041162071928619577579989,165508845783010271029999256279255357911,11107110622448441762810362592906628391737498072,56377825827973983312347,22717259500327315715018478680938972,290168910709783553533024734,218841106670827722264287712,25962752060549764244564007510252002,3367337155829698736953710189028,1897362862736171541379600300839951080427816539420003131967439242377363656085281254,2476177510334664025948669975015,1897362862736171541379600398931638317748367294529851183714679369972119672197356008,25962752079892577376419072032872937,25962752096824622490822376517245419,12750215706917776443907634134683809362190406696265413880964709428216810127490351069450292275911148,5709682301696517112872505862614483629014391278,85080895838113426231216180445368457711,10304583293723303614053386203896306,33059159596418252839412,2466273990020326920764349258229,19960198792695831695346800077249014,664292329748109851069134687919590429301239,5709682289068607466861098061079554309782968829,411052931922660649335396862,1897362867263757589731329131485664706602724696929753652884531669180602045334198783]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 258605413196085761496854315961841410885111900308818024342174370937555859101518774178257884090304871602603053414525143536131915968317945924724081056823546490619450126021883954499103961397461181879211495699568205832218017102746057551799679891742825813985413493182155344344419828251606168194352741424802391059612529094727706921178569667677695381443904416188557555654354639160332920009430108017231559249046022217615708702299950989419873794394703480034578293352125426119540942847477438505563905799885127750393569966841093567520904130300866210118689260540052806971834703246585322594428186794510719301014116776348627556818141714505898060888039409086260619139804855784687275156891894920401235280679169288253697061567347703069192778348968844254652291655597637480797625653408903881477101744886608700210515348604577538290688605232468756054974786511288969598463951279760600796049926990160058615406738366723771860688801776759702397738638624513452972756093179232334342492019533479802863965352736406331193210698900176763566122659273883015218014558722885020534081084293949046959997050329867509478916814287621800803282748531589100657151053136204358152269895717461353560193596440923065566112681216319228159807618555841306638136516471822921623982794592837645527659638435079536931980142385451724653150934534380958186710578542547366135292703772838992487984581725489270630070911825148901225051185208481875141187830607316697424310995254008733383974761235404567469375716130823937769892904371702635058491130460561864900208139621733491224028116502518779912178619852194437625760964610172491434286974367840927128300711518013063680710329998778358877617208232271590136357501243284019391784674291175319614561878089683501508924299440308878031037314547998047569660554998161563834579861923689530826962480283186047381765232164098126711214418670390431661269999324728427553928252485353743429933813890109689101008326476381096081281585515572725362006394710945318755227976274485444039753699157241922819997291996077375365483521636296669278156227203952311216305799898814730155018124784138747729153268684688389641990754833806630721288334794883702911395179178083920331573488049899382805651555084255535618156310861615875759242931945821115501665540522076906502638208249957708173694065068086311189050255485943842406131333784642027554275406112815262455660597682199224717956184351443345679632804266025436045368056052547852675663391687498948732334386887774603802842658509438923537551108148877490581498060819531277444818142899119428171385927593507519674658063604649104143487766419797203244931299694539922690663496648472837037980707746092414806293138598181074225038224589424698587748219126308741011020409770453337486150407275289464092656001963301541480952889558694651073179998059234354126951573110463853230705518015974800021622422295798208868715931793327423560230217823551201274113356039628158508557529239078293267158442121236803672722625018095887576114124425049004126488859873521103355341772601119936764548385206505529573189343548777764392441471920077246968055321184062258960723926012288045071972840082370670927394501346956908974052636983874250902346450306912931580391695062685839885336890961037314158150280243849564258683578821421714176269926771635058115581)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [950852806093569372071737760259,25962752021863400147132920974187013,761599071410886722971444876345942567947623616494878663909317421106255367258276640401724440261924745320983,421300394028676816279032521027851215055091337090648213403718294041,513810151120622790387407395,134469257745065513670484296838644696275390972828200,470416768303434130283290592271558740200935498278659481285735568427303112747216915449256240034373874672293876869569070,1897362862736171541379600864903083346540838229762115921121576576756484709269314120,3451282952242831025100928711548241730324383473028741470363512554134092,51428123444296828272695944667268393720377260297029257628916301,3763492480381300654490329717326,31436566948994058132052,696981374102753636903678039636835883293270,421300393930537251710199111648405347903813764034776530966415317597,3451282951440342883928130109256926076100076746854932553717335563606623,1065608983126449843043044246157962888101693704470960746,1897362869031346135327327756364311645039030427705541829751443780890252156647414380,309521760167576760308505197,696981374102753636903678039636835883817585,421299188653432297788390547220087545113722264319910628367168084608,51428123567030448913555414162197516792816702751104718877923972,7847143509089494161690586295680437671802905730046942419594,304676020545159097721559691,28272909954651120013784496603530024716502828774553062503401116821430901391,3763492480381408787072150280929,79750578293452526313939875652687959617810034776880719077710565,167502930630754756902391708598337936248,696967412583883564673603673563082477542293,421300393930570180438214404888664889239491259909832376896231218118,51428270743472322501847844916098810766661433328737254229580747,28272909951364731802368383441315054454493729257060395049500813013642288080,1897362862846639927785368307527421685808473840475177664770798350392953754876812241,231611677593583975559737342227468378264822803632939909942898213380575514762194,15416453767772203485967539201743830,28272909862498043891569499783626511018655127396599099917740620384037673943,28272909860851936658912928634511071964377718235105591577978980345695869913,421300193063161978872375921188825912121158600140385931397646162907,290434365670774566585121495913233215325753444573285654195310267105785657132760524467817528828175655504571315052516054873135062015]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 33490194541298879180345166715180331987967917844836160102239498714351102572332676515824717057290238881126175677462844603251740181354836679076562864819615214331357463785834541622542930261332812574459224850292422637823587111471600058184101745004716071527320834353080804921512196704890210044999051012767530723850834414389348737072378421462617370759272281806451873454279091289645075329533351174072490493164423557287802185648871977809953936103751206765430145184771303971978013299430154274319521370546395319525013862964838544744060001930842594882826584383438985096305746680997224222753367310328879304836109932391839014503327158871427503148272938594524150434542194293768586579641913713989661555975153430577639123960892644005995638677902315037989112520043682407350599330589999849296417428690682348430246171923363529326498029321474152636607184784008824488417584827762688992340584072944611258879927721093476059319644745162724786632844827686683205776834025719235638928945930225225599048817945079743447884041970938186187596881964335089950076394284788006107590489366998374036256886989196828407346456485111383657919013207981517319434932663451523904594736788413908097286930917199993579240179780317980890685896776449284265154791279563121563447291190550948821139495874838877511537642549904702065440113150756499930695809872053718023321259501826529057160261610382048131102716129180013900072639441321147294575903819491062969374382170234304237058887235457557779440567388079605014685227262281120883163724602712441122027662967340320465909255639335853447224874696259700163446969390481986222014875490243709953195723029016707378745284641122078885294424139821557676444226103476204389335675421748327706516250490145498818837640169696540230247081892307489980860557745716043011886505144512056052349321953795706179515327998281975409187639143362979542808468860353435146277140371963272683419979330199435571064950624089214825402208808571274591029758387896326573411024596383217091448255095050881204203280535096343073108448072981479283714665002727149909382618314395395238581303053672409097072861617379720322254987508989555686647659615242407696695539829437396867789600644812729773658155377646353883690136152907482716116077447651830110296150009327431389539325416691772844089021894705352830118879923501301453658051271491457382071085454949755123634054110906724164247504403544359218343294151177890463773596475691064340576685662318681624421670206869378414815461785938381411383191127523152047938458578276807140215139775293818253352499776104753394911951966254847802733869345597298029002775736656954680004251415981790516439619882385100079114885196199932144002232855913022955971800693176698785257257082855413864467993172153186704467926963414604226573763554548156949420572871685973849561158918593282251024144183974010789978238590458377585281186301423345331117774836682983069881607355580014287825941068888925532602328682763477540001258181019165550588459371233253206190825819124407695940705129158682929181038220870275564493041059061)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [231612230528610145485759685016282662357568079524915548975266860238983387847729,15543233682001649858345011956012670361694467975137063028632272978798169158853661203627,252571818856393613757007678943158770883,231611677593583975559737342227468467505917216854880086021408884685273341795524,10304702164991035156720726702824650,1897362862736171541379600938480828238840161564386630568403635094904827384957181145,6228816244217174560720313541263894916409950695268202323282,421299188506345638516628678612603774862955861344026819853596663178,421299188506204959118765711858916226846238216922453792768983473547,28272909944782712592205595731512940866991734482769602588821339694877810138,31436548934595548847580,7258737054930319032703215054626768299963312431201497161184,2107429359379724956961259333906079532147346658187534215117374113866052062997219668892157569616554527935920475152418636703667973201407]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10174915552256432724716299732876428068313969662137532944990159240802182637045795526352324479671423541994398508149808193412307362705378394442182292938812113264479371075130286800858064787898306588837984659932398498753952639527123696937021514151725581047145074333354339203742940061218778109681952435506675915393189191460197628194476908926683023867263486397765762364914788299049777207432676916821059819296139185061544251796228456833724629530587015834427413331958342041416011398219469712446665864692675890541504693020506378938915357834195993987465330769013269799478498665106594662533384297140265244847896139402366420032692718997544348362484314451126728703666544729002937793308533284350568613756622473498765133602247964567615117302894310232412228260915795076147702202048916487856977649333716046505663694347144225795726120408309633932899878316639631953922589868142289143062628593474907719465798313331320813036892273035954747618673219562331858624026578885688371436930679730523693492649902763666945361894901234846334168783614799506378085990333416679062171135725136573025278796644295035903680995306548506572507270006304717408057805277279601858157614144880018002955652197389025025801103289913831445200418952635454620327490908211796548372151743414353394353698464424585247878778127566550716473642308530118661096089050888510217829266818003587161399932862264949712061098130870461315220499282600247919174915505069063576568539331224768724322174057772814675697981098394454294489622374307970679043750703614205214489067685598044861035948562011208355533865222712354300070876363734541288314262988056205034037478635721079861115826088436084267721394534675682118278105823246297673931557582603497414739975735132688794843785015763380832224936389781974292649566756748387754403632924876292339432207792966433403810459424241936062848857431258273045399947196876990301029275384989233046600642660548241604980767230813784544474218047817052106772382614217822445034850939710277545188429627158527874325341506879281899253526418629896918762388103155963038760166754370118008265756940342233507056402222026229684451235837863494264416342303097030358443934619667591329967037979675275877217723945216288825763982174294672389882530457516701973128076567004086380005405604134999039165921071082620913369819133819756182548495480664227911300830820091254312797509710708950641323963363998159676777670104761762416099429904372779556280339841940545786210835842627780163599588292809093627638287250666698564749402260867558744355383091290046545655857510450026813189176275465694256556078806766857035645104209941025433930667529926633996342907370644166765056170494571921783151669350686757576320518720909595536854341994960625038134388762896444189320709687046505594814296246921021921219392009490464021207308232691346304317978030359075660098730858670626560412109)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309521760167611957566512848,252573928226992393678359785033706675931,36306507388855989280523,12489773150332339155180026493676806509227679528,6277847117306668229451012982765626738181126185190557654859,257528356446190115055902541,72450228210301701258760147431847206736,297422760919513692418056017,2942329484083550045465926693586251797056346789259122794225991435531585218200936276,93547211594870677592540225719713420779867553570645,259946208121448173377920854,301049538270257989645082455,3169280050826692272139925954392,10385831759876785952599403114962777,231611677580099065109814441955217917929905186757468398717783728027914545012570,231611677580099065109814489848626840872536198659668351070244048141768024432475,85080895838114635157125884663571357532,253908023169185266345754480522927447901,83086648671663730686843616574586756958,83086648671663730686843616574586232672,16414704314583192586710905811185851363873005409,57423921912040299106846996126899260277528337338424458276153810375095235577526453402295784162980044010389153980258,766338759660052605725644952627385049152653036866150243,51428123584991573820751430340196657038054767033897311984852837,14168810935221840748391,421299187844169879716315022099680132140584645193956946856263982953,3451292827882920574739901931809189773169497756142523007491067981242219,28272990839432657726379970869761871895110888788513971526757972983631748973,189999819239060205644099116815903844198411186019453460371369172173137529111814812870057839,11348710528178315206936670487313606857473010049591007780581834058769309875773369894827971171262321,2466237717670549623838492696435,22717259500327315715027275578875764,309522645665370678268043129,3763488853160777663870545043322,37488107697127642144663,15543196571534717266981687874511160527475260392551111308790573272154842009587742351256,12750215706917776443907634134683809362189720126289388557328768238718623078411090432654807878803355,3451282941998527424183707108715853875143046940845719424880959051177885,28272909860851936683438845426171887865167748745071150886642047295935127462,28272977359459926997939154594645468162727273338385214794980143452465831873,28272977359449480650117149051846482501344457168859319053180352896397385717,1043088755103476017093489998146135574497053410095926344394762628311249871083014638217987006463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 92118657459550682154817996288287244424720789641159113762489898657098098019653201723705624453055834062738284508289412830236032384543756549254238696893461021233111262551212750285836549246894964160734227148984875270669355538406009115078549839865187976509163456060443640723447374115837249858883467473658274031533679103491891652531390016084059270295424746350764926518680950938972458734776553340192618004698222584953856453322048098258228336460906828674496123789930539304885907818177773399091785623591653493505051733111869774547083060213549808158904325064774315537701690808457419945635043064391875558188786139520990765264683746307991666317769697926182916118036827380160244035784721068159909280736169326205097114988674380806863507405655242075855666689088814719915006629447478781376213842339949660794935797338684636681667020019329513145646140576695918132525695108601972537697365203372200370205808782543730079715447441170706486888857886864762884836433892530641991990880732927152116309851274026930221362512673901138158952368338476550942026542150268498370019952438442420566570751101029931746532306945219410796714394432190116733461434712306324879381950849321320031002035262488032056414385008410935115971343267817053020215539605082785923681802453401732061641393731849815147958177818299501936484252616487959552495270243370661329557609122735237669691786224463363646950732957346456402853482303303198864685226760624735193595123030000614700421049510347089949226388283601571351393805796348066155496900289167332531925148870844344824773241855774676223622748160645132038426838131692086134555495649348375805120596838197225259299615942000687123207988933482614481539639341863012891000029694058842030289522553311467335795165999571060225841351231092675326724734363403474368466910378053166784799669407991320499907429169058785036805674707885192571317837336085059834439746896264880377758061616790959919225287173976242916948890233818479711121261607979045242743973244158332536179179724246609377973973749591129394470826344776661078078668295182623916840323212641791633689721998756039484157190615413499543501262786323210811891397546261268807636359122912493079002857306315764094232947166217800702559196895994600357415593124722065319175640948083371763910540462813712047623793980287417874201827639793373487023712397289874542217010245985392311888995543009747228461992587943191639663524933189947552126164499331494979590082139522313700703838303759454899724179505369491916095078173932840701442826477755997986292544967856212079468035235864591496523770923873299360349181002011892878084172071440801420155419966841227721453258206679967865855445767352815800954394468330001203491576234071063378289844402414007855192621578974823017499157587319229815460645533212537679323311070518992923630972082915591213027796060820801662932148692939955347133461609372549355067465134568921953638377843881497233164107448065293656429363271394170694847441388736058652734522738645718868492296624099747625682920132795374451700953878513208721550148592646744704209712544799136333097295893889560366210105739741)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [231611678321573292871420237991605838178826281809141784007213678025906802565147,2476177510334555939558418128926,309522645665335493895430175,766340952269124520619080365437996086167271408705380386,1897362862736171541379600570619038150326569872137586829677885910151001582382293027,6277847114383664954789207145635186449893356505072241909966,51428221703615014793404376784217565915013490826918116520272079,766338757340562764893411745697849040060342057240011002,6277847114749040364122597652245587819849906679786117177604,295005056854223827994550534,309521760131525973862293768,298640689669089370341253385,290167877674017455007473931,307098446130153936842039564,252573928226992393530623672071119347982,37488107697127641096463,257528356446190116398080272,421300394028676816279032515582003142709208908637872084771926876433,1897368297558592131812212537046379007884382993004561657850536112656565951844491549,127330109592268268946957921791910089785978482148551255311990478484638476601604790809305402,3783299521305122776650426032444,28272909928323047072116291078385716312253874080747423347589958349364306237,309522350517465499452088638,2436545286334863663238428172607,301058836564314606005330240,23041778053986332737620790573932865,304682957223349409549295939,421299188506309732345785520754800851385367450876544883994527703364,421300193136901355251393851103006749367091082117215028413262111045,301049243176385011509764423,25475944480814817207829395441787209,297423793991242609478181194,766340952269124520619080365457338899281105475500679499,680641838234281959679558098836913547518284,5709671396707443228045703959955864164760166737,2822658050523853139839573467475,114733454310287781233566183637665365503833002549589,23319422840687685443927,379619974628471217819820376,388082455365773622042763609,85080734143383199721626390246577938779,252571494337839955330280902384207962460,23285474029140240721545706242744672,28272909954655138339776099679538901074263279490292449709232410469648474465,1219710258334838891068355997659837873004900,2258274672583627942038856704357,279289906697023172663288167,14273413469214261388267640744551783389471744362,3109856503562993133414639051117,766338757340562764893411735680689403585619536271810929,4103816290599479792122311665905450514641461630,51428123614920933316756374320564388683016896354848247225688502,6277847113287538726791029957695533108383542951366338978242,37783417923224175550917,421299188138406029310952385850911471655292396304513453804298871270,28272909920090703397808717372544903046591358740206583984867266763892367871]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 102213572804898175495391384922122032998939882884595683450741299281501392870330191240959428971475878942888064707098795245775531293826502045564427925281073158966962942822671283473999069686347154749953117263792308893947635907313012138173334368471087750747571632507407943773536688950936570578052304614076961276327939168633744990587813588963770818021477724122171126031288246221052320457673070107088641037143053541125557885628949904846510867678246155308883893106261163582710204234037099346330093945147629884468037967240854819627351272634254643197969143341384303326807632466634955130059512132689564360853752839544024812687933410758401691994105445189052132872047315073872942330989332561117777313613122827121401898493706337624409672444078510927127693294359764894938312948577547832593282504544950101602198071280305992875532626138860849383140975021462169690993997584674113358800325833164574557105533577600251465213672891751738996513087502025974796365271187612141856110019791627011480722189296679116863628827086591180364293360177585547997633619525738895152455004089822398388874578362389034859275056241488239962070227957725713837397330174093802068312291330238932696901898814300050978683110375116426904929889123613170756982505865306761014807168969811416794077435720268822114407302313541979150353728377446382923817955031449976267028544307512341153954548691072240478594017353899146995884180740219418265221583644124496246065761775312938507483375443561822399812475954473730949166902108446179531335286582682080458930854520146917540717840596833269478451167491054887357144169646090195078972118495866535763245316300059728488611066687065018361372669154698704206582293521788552889545408470881415780100817965596170435493205886644178655983116637835021767418216111686141240583986391425093356659421892714953664183646889760157263707527778003794457532585426368878756224555363699241528406234353070178846212969183350978845881336821418106189919257833371020757049447271192155939538505102622259097877886562598964268950585322558769865466882105193125433665039974069970036761437104641068795407082399513673347446707992817691077466017386934511938205591353193400573749751048174392742042757477709177050531225665456230604185285479447894440348056340090882994497741847527840408837700932460411066195080322935264639179484679180261340510041810097558135262920446176539505716196349039390285366311706333736809245990663436682977199951697255840446745302636024380457495052808595545820238610722020152815144569909117490212490649869392633135723517114607863139544697355298953912239148155254319649666823438529594334652001709827014186748299671899019916907531876562672748479738617811627902164102537346173021545751603007085072534321811859084662163222725428080013961334587472717667057577147590119457028615009550908460444506910540820701545107458727860952524881009133350991343971155317085618995495609582098158414624153334301558480746127384776878009759189225485566567089527372157677867441282518881158792200023982651635902802256604408824091518482159741815159507456436171597335739383237327057251413425780)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1043086264844389612348325984295178758115922867937822798228806503234017639986717435410203746852,1611755414727234872059421899379363935592999,27585225986601521151314490605478447,26043485543643361117174832053298007,26043881735236867899202532417643358,93547211589424165636402799765709083646940867896199,309522645665315703492354952,85080734143383199721572292067951682441,379621450331966111025308557,3451282953047378933071755754912614720447329804024905915448165393146767,93547390322058820210891267514885231382348793029520,3109858921119466405711731139473,93547211589424165636402784049673428656761596715924,766338757340562764893410992916665242007574650256860070,766338757340562764893410675996761187094472963198788546,127329866691996686664773714807361012447766276686026067567973232120620554563504938057704447]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 381113360415522813702668303648708517666511490868982988268207804962025042840307029960084545952775419212684970042716017584928530806192368637628809159671090730008210120284804107466237765920006089240659650142330640340715745663563867485941459289503233487359771493108828440734484326041274867320631644135976276959008729458197785837954200452200974780926754915342989334486268599464675248522703051922192287162429767630843004589214950469475325207871155577399972092414120753065020515668719242895805162325447564167956178097180270925871484954137159291486516865975410055641899368000829340387409556310768291710484009661707017888929595446488222873288453669826773481954623131344339830973323386665441023639914424134862305883294230472413645156650778587335643001295200213165123307080698279425611693518095845208517656545582893914243313307727230580151000357419161418132113905842219403782332350313897236660090114022221566773417409078382203018118396338308541497158590431472253417704714564062795182662771845345027268883620760966415741150697615965625511583665463236970203205732658654078089289412930802307954954712546054212924923348725333749155495577859646981836105835208648105677144252214151519988885337285979328332120814283291392525590135157082449074530419485775581327557742971247756515248695240712090058205373749940163668504136977421172927033590055673304810403817944393212640936058044789771809194714923101545596165025104091278361997807410931090578205557756780167815475673047503007606627158380519507861841641558895785822390654499121191004680607975809743215370596629666402150586896970206117460060187376394790306499203514182399685125826558787919406161333514509744097390481726214610819231516984180749344485204937327670483113909883110701994301107303268630534136477803246831831891650736781871753539728178943486971019491533381187871290269664966096504637631213227279132903789272060624081581803669244685412995056935393582316569883284706140304877158821213456989024215606145986847748728665700008637446570597845438221381373544939860727271753295186722507561513766543147090215728994423458854757895993343707007812139772122788129731997336735965109255389507695365232419055691052736079429046742550419952640675179102984559520690625249742442010639764465639456343055543347526336344965008475705315354101064382767031058816291291320067669634031555843418747715429724028938514227608357467941415814267547768203170773951703600514463399463509545966736344591651853183497691117485509746298196792341014765256724149074304495394611086583107383799598691917823712845589495866613953642961558543220808008094919006558851219971210049094688772065552684427762170358101490912706877012667665678287432731124380075556297744265827516589247513823408703511713778490374020905603918863714598317013380981524684125652258960469326904101961494183400518847064266072937958844643335577495572137657843359857936339779607495233580253237531019017)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [32026394321216353248307,4129922732009214710133048648756,766338759124638716323478134256571835754495239615587381,93547211611204231204745271965955401936592427721782,766338757340562764893411666438254454486024105153700920,421299188408125244503348824924647524047607174445492122829387113529,766338757340562764893411666474522229074462980394886202,6277847119135686381771957101682091690995365959481217164347,6277847119133545276114641630559866203146725962624040608828,93547390322058820210891267514885231382348793029693,93547211589424165636402781631821789427503247303742,766338757340562764893411785319183852110198629060224063,766338757340562764893411725898061966411945433902261312,766338757340562764893411666447925861042941138551350337,93547390322058820210891267514885231382348793029698,6277847100133890170006828371135364320778169076848626934856,6277847114749040364121932875928990157259475443707760518217,93547390322058820210891267514885231382348793029706,3451282941998527424183703986012555998772067104397005786035457429218380,51428123596948847548677455060091434592531036092660243189638221,9735178014337466591057113727134760695533451510849697096782,3169277630613869799247730156652,25962752094399687247816815367070849,3451282941998527424183703986148680244708702167570373863586962493842593,79750578293452526313939875655690023653543847061209974215451810,78143640249193536038397913563348861051021644067427181380150435,81960118104308637942810073532983680404587263315071783855367332,79549711037920152529497130394471936500803958824397594602415269,78947109271323031176168894609844000524858132701729047289177255,28272909860851936658912909998045613565159413661988314872511602837162992808,671417287510496362027500122394831842142865492225661766991503860905,3451282941998527424183703986148680244708702167570078535507007424832682,3451282941998527424183703986214023765457383632864152531370077617824939,28272909860851936658912895746218915189307489154643391135606005504319562924,28272909860851936658912905612871619318821577312612335397673663893576000686,2327189436990686362297192329293291800354713430239702449065816757747446715775788207,15543196571534717266981690888034980865060133754271908873772479531937816724372095378609,51428197183673207290625858845751939224615796875588817875018934,6277856101522608311843976909881828518629858017039650563258,696982702843813119293798148591810379392187,6277862087833314819222329872194710364563322732191192720572,6277847108537658405465595473058154577047087902306402739389,3451282941998527424183704253861088407879926310452249774429607444784336,6277847108537658405465595473394874267732711337078964528420,23042055367062242984571076682065189,6277847113287538726791029957507383147373639754390117983529,4576211408288326955,33059411797997385590060,766338759659856601088213089638921964462680365662643503,36749175161640532419889,309521760167592153471821107,85080734083975371739830841334800852276,51428123567026429025827417429131269923474638338478011866588469,51428123567026429025827417429131269906549676863873203420702006,51428123567026429025827417429131269942817451452312078661887287,37487819466751489385784,36750202129710532732217,31879811257309774587194,302267762221753456221332795,3109856504005696967994166814013,2535602256783509215467315275070,421299188604416373665985804480008946908253580571612219277843539263,43844125927739591083912949168477234200482767660305524391867318190396319041,25962752021863399948954746429089090,83085918386032233683047832667863655773,3451282941998527424183707019442079059982443573151435764781739536196976,51428123564024138662892319967195944658279621692060157854262647,34387865826016434922873,15543233679287441132559562761282861058340611846969712139111633145967505973011421242789,421299187353768312387617290364798712885935545021550756524142274038,3451292827078568739396800477894369638636623537833107191277021658260983,4326823742584786023537666192282773117016516095]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 503891576597109201495560872008318453507611766222554502282369739045921094642308012786782669427670818739254170324113382562805810897610054418688359729380099648784849583440719039477681492453377977567322018697462887323793261519120264200912743209740463288653396888730695013785524604494765218393237637600800672882156277032752709993049906170648310466960923331302177248769556458054101543174333350042009240396319716200680234999051369092033046324339716049383873287268409253092422794073636942794606111920055060417089654558032112552156643159542160622174128371264567698769383112158492040531631490669740984193886077631207634292162309571878420547010513112289875847161851960706696798097556111252618027948772072637867846254418567236109335670156385546880832963589209465852338016873924336000215127713960672395889397980220213347752827445993291482532102013876035797972173445839711861570695767965922776942560516327418569730516697851823370732150660998120569684804109148351859663741200563275606931696556906042817808366943871095102539141632196637581320102815083827540282169995993675818228563748718951380874940343877183442732289107403378649137435615001661715790338361417719650997807675754554709454306430765818783122779131406796578568160721705877213503750859921788207129601365849201507783193600919423845432959641870591025106210774123271287475363147400101088043207646648779744117934903212935656351965032242257795644567988451199847193486297380304275167559637217393114665163338617545710323501133296191213208211834142596443461684541513365593019708222385639238076859088567139314910272427067560861567786851815620594695538871625758659951459660750210566012296171137245539637189907459203834076994776101502699032394987706799458835308304393961923493303330330140082541877773595270001351088885174822687786110835373896126736878157920037791820846726266647296409763844817268064322464294551095595279118005607125715279766684133710820950459683006893632885474593172724965435116557570738636191709920375787967820106124353679729880583979553836481747335417790013036300159937862158707625688096271578888804480106588844512995175001358285094453388400549373122145062621038630538164037685708504961736285694868578740214215030678725298542808348295088678038234775711458089683177521413138251383360629779380149007776656834734251659079968769428171914249601776791868457623012779264179795505004251489952737267901261932659866152661741848819963567227875993354494891511206696436905507417318739208522096302950397565909250593271531154226145089281718343919560498419917970519655224930626507696042847401441611084961167122191893820276857644075521655532911176779537430517640198860371032026836323898123726188527672461084747320708790544398825183416557442255937489000241975052337516564720197486337874386681413182173733506721427665238962632092873443783472849415790735665454121076376961621667276891252203056768538836298938997828527768375747959841989095822077121126725624164638352768292391188165279092783135217472960247131891120860658331880942045952057762077474228808690147624614231619697880790344525573834230927468995263700609937441293204631765134878931154345281109234131648335355997938436383502697720035426316)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1257864355311818869322107758083,6277847100133890170006828128202092010330555895922134263356,3783299521305122719464814519871,85080896194686101006411829217623582274,309521760131561158234908229,1524632500164478726214872552871754740672071,6277847115115530886941823416642000710979227982457677456970,766338759927525435161244054940428318581460667653334608,421299188677985139093608230748737911410212872042194956684473837141,766338757340562764893411666453970490141014284424881755,6277847119135507894142600795671728174039278988964798572125,6277847115115664762191746919936050325670782218434501322337,22828256846515052754845057006114821997900666330909363279564320186296326204223537456739,231611788816937753890466364946843524333935096284644215924288792597654513034866,6277847116212326213519206714279226222860531762760885642868,51428123444296828272695938021371813716112684451537497929721463,6277847115115664631521323936893246847554016872662794413688,304684727138066730312476282,51428123617916646297875393241928767703377609258867447741458052,51428123614922395888845810300650229506531874591422297668494983,6277847115116021595892994892846376558819119467851762542219,28272909860851936658912909997376531308871551314497259898781371930290071183,28272909944773271757626808004690817051958005905786228401035113757389268646,766338758411014869970498193732264554308206188123039412,20771683422316459934362984196908728,51428123564032907806531665611630375647321057013506079068169938,766338759615255110691151843306284569313183846487729969,421299188236494724488689077217768797351266531174310115835433101140,1897362867153653172479601325038923104553506956070753007402331142764181685225301853,766338757340562764893411547570623240877610502168946527,85080733776914257448889236381496027054,301056770294751575146145714,6277862087833314819222329872194782900997997395067567777727,22068380863841272622072378266527683,6277862088932117152979878352627226087204014657668329154500,54039569585308681905268482178555980185763986298095758342006725,3763492480381408793662777599943,6277847100133890170006827316687749418434100044369238960072,6277847108903033814798321202985488137347189211686075541449,3451282951440416488620191114372257081663666337379617951157725606881230,309521760077412408784889810,1372167394161502905825408445304825925380053,244588336937365125875562251695423989718,421299188261038598385369328464914036738332132253365054391410665436,28558900489821015503961362915043294,23319278725499609589727,18499786111760451003080585176000482,766338759124638716323478134261407539032953756314413032,15543196603199487875178681521965047462138763579658754539696645578598727613926962276351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 463392805517517573824416339660489090646766455652829729965168130699044878635824702250488952915249022627563131827199588255127914473211175718226127092413702134494187433011835850133101583348505313691032022197644992783040535967872018540867632014390302436469415328425944138815650482204757052705121573660206575600444842087918337079057499195602440916041136237651742520269275879008436132976138368411778496691097736684408080976676329504535646761494492406498768563709050685358767018761767729505615979095539971106488002369374685342280569486039490022884590410588140545719158909834388159352879006392142090081534629384373013434527905175812729699589908268940607322862154059662528880278789471177892771910631599744580811370089039693972214427067897931164918555287226412489306615356887853390469986387094902537116527934505821750885132527762162017011639521280970340266603573849521815508800556973435905558000948671001491601055141266037283283712606096373348205595329155765204803845573438494902676825362377084714347232074192726500513392310875990981273703682018444442591838149762495821181258359166251061204028648737487106249724987351444520247927288659005472928141258960501339844259931356171524048465408006358682756685921600524053107747327180335913007800535230812150142952010375599555674503054755205570786727779439727629755396412342487945259734149554531964252032003296062235325243546460046618957759252415726639733569707322634555759191799892850770619618193015260944789147429096648061944758535428791476739060259314043166206747882710825824517178984686922603536592898055225660272472186308784234829980979019575638646311651937780674091625575888730098891090647860942315466656767464312397714008356643671702745141902384146432500021536115807888076496843240781959989905750209073042770409795808990568352619598693445732773118440223995621608833703875924754529788447436408041428122609703399690979121034655875533164782419363156430745388778677244027599979179860721214972945862719283497559451287028221988574548682535475995117679943390959080914271545148936082396706782860822858383519013041895907960401333318750226183369531558020884649171921080109233929755498650088346113233648513143120352253844975048895521436683389107444077072010913552678284142792802316742921869300701564224275604770225035072053517737552473089976605578939208379437138962255382501765559461597449695620972448878966091955481170212728427092041434410897094504521770458959541668060823804260112678729737499820529708770090517078350563260338624486875656696700117281736586265175454202999423407710143160384390316740378591542303864609310692148162684727993565252675907773919710158429384530960743766008763243386525433275553743570338910320697628595138525556414442688913527485935499606753231955179703802405447177257257108117432746931255321931671464067096905794578869873411381335098905778108030689238381057422968208095026139264970668893014892918611012471114215772515497415183315119842403639568847007225049604285858150549520539400087610729673064280456759011993037498580518456749860856419646742323485152565413950135125044059243642957364776819392843535603797345018)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93547211589424165636402796138931624803053343778836,6277847100133890170006827803475483426388473261302731417722,281713662087026933195384955,421299188113945970341678874791977851581564328696735905333359061116,3451282951842249088377193282859085774978072864213003967431901994461309,6277847117673827714735168778705042596087451517940656941182,6277847100133890170006829345433846140028597263950314121343,6277847116212326077404265860501357763371168498284724398208,6277847116212415280385059982993923906244259091730748319873,6277847116211077235673148145605431763147900190040389494914,766338758946232754735233149060213021133733001308317827,25680894418060366620804,20203696699860567391509100359100549,421299188113981892956199653801103660718536513325054453920423651462,1742361375101885261485782379882252998781065,28272909860851936658912925709500501539029876319641236361842325375895382154,20771683422307752566704254169950348,6277847120960422322778270278076711594172651002775317948560,297422760919493896913397906,3451282941998527424183704878369070902127275389483423933794337248029074,51428270743459168853291060049979421901092241794947217133316499,26043881732821378235887833511897529,231611677580099065109814558701066350737224222233470706427685735029813459986902,3451282944208165332715193507897272669816315458661793408097174873352666,28272909933262976100431156102396886003734102152688466941030727472819120603,6277847114383664954789207145872913250725333814996928211420,766338758366413379573436947346434423095665985261054429,51428270743472322501847844251322266352972765618706348367587829,7009635127970648062483312247847462731716537373071885485355945185899877095889787598757944677107105640401676799]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 307146052448724892287104743508670485532044519556752453372008128621084403283411262489969397228660542573169454556916616712484472532339190789275499163846635900164512351220199012317575562207552809899980229232709395192340813194083842286673316012505845250825803055883530409170511300534292984534395070779405489567634695057884135659436007546462296993739481114541815207953044489446888827479735946006252773751110636175219387256647210939597755590972804918400808971066697119330656949374330115988476412415030441506213950367703634941810819838411840036311767706402504949544379830534432539522463852744737252514780646749634625684959528554400709130848073797006080024254137228947027962502387414415687488848158459892530359735927113664932656129388936432550970140905943258424840383908295108524650444191307206283021418944256706984688351027680936594087091188458060154315631722695806951597916706750429285466816997251433642114042014625983284999150137665734147401996386744971465543960248955345193993271047611305662706461161945734814544413603492003244443668522489392480823349477351980822262579047042110992412482155311183239112482846201787606948259234131510033125999631306877018714889541466866419075086081063527397909679670007958863705588555779568128931635660478941751894365909016898777778051453865933597496316894791516461226999430365907683600765108765975539945997793985175685340944631316816754603120162430413875655362411074624693236868070255611338905090789135916104481329864461332496096529960891896697227680626485130537510378742278117771774990364254884527368549424283865755742220635815780879468333257151658076126456302415283194916103048296466942538594651433925555938451619790771374100988189151692408700884013725563886734550463456725984502451892541875897918712965793341412767407215968689924581152755813249677849560235586090127141470385847446954538159270738859364157810385697055575217568555071805802329782750576385004573232613566860932478611588171328227257164149887939229017036807723586601099973374722966344005822755700427888596445134783310371717900889002495366590282029332210082413497841668300182524454391388780426564778577578736786791321037957289595582491409967574996819526154806855040160375276384163115519396127598161757416704180198845735529966386030999081955146616843733286964457737167244281056738456991602000494438587212171084086108471838367720086196367005285862392544153493803870283912341179272135548657087848201595749908779868782829059913184778013936401735483928930744825022233418925616476222982860722075368868213950855266562018267509592509732560502591854511235912331426712055232367609105409148800328716715386526085495460931209564570552158662776994639917208227954714521228189882594285738461371265703015937163462892064003879033571378869740487348691500557990490810673714961351894018858668988367728309388876973793605094220416480369998217865885403820457931751488160350591658854988043635110917043970373474750471552158998588147616156479925047976045055177)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93547211785428803068265765259203200941657751988980,93547211589424165636402670409760887096493550250748,93547211807206874551205826920859175817290917522236,93547211589424165636402727230159906769190385527713,93547434923549217272137550586321776679071804992467,93547211589424165636402776796118510968986548481012,1434212593388869516527506538651374222735440420879299923883289247072187663388528047677755239415,9880097204898633433186379719299170605894654269008744560476360323717681244911090252672167148268540,147223221173868380795260127137525257643784395162176671155648730722773645218884271034477567]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 60684996030768288895498587999055500016365816476075096757167866379176509177146147598885448594129860980386996390120483520241461626251212658672671894516330483395199810788737502160898724776130577376507003057662719236422930399717647540919656706571840216963411796999873941764000395762376730353754325568333357725723866438563604218866486211777920053101631161108249097819557088660118228975823616429566601705321890568827815772345972831287283956399060546556541631218920933326663356769268937854794349625315045710674717055866907669039449721573551309435549399847379025192760774100776485456891572223791368155147305204760629512165417352265555791179498143050423646420618532654223618670540331257059569254589143367470047199649589697792339393095150147810633571853362603909983561758021517622524464059669838250801458445072720278327209796773683672760105248343693118135502938887387297714215037469642318265150322090403460566069982435609140935486819609672901412764044244996676862445420401720136885192331924742425664712734614014758624111486069857548939863327595315925652667460610294705603868262110520931896467086156715493348875842659920208472333854882433795674038317725769837463841201288293261947789465508103015253805427935335526917468022098201385544861565985814683367487146500050136717188175453629779025089836812930302632722072879574770832826986416427687690097826915987205959589426286237731561344549304034208994694855077204826570027862962450271340076288832229464341780177718640782356119626230234584434760997238990415294969673332453161539546317432817415342316360514729478193871419076278010162979768416910039850431434269958587285355195254595409708735918132604077774258383600147258449918596726310653901163940247784196607988376275874158026912414698997464907420629616539859834211931459765063242056400862694951696315693401565042531900508858530856994285082924213741760971493677583650365361776851182698698420435332985490305108311886748789645656680924867558976162937687650287983785105623578487348055487757806526212793784704345779905444060658164212469470691652812262540773712713044880397701707166527035606720806525431416524929829775759430792125022753016272962593544298559695464003923347862326626149588572042272717087892465718726385320713645363050346802194343563241285092325127298908845302191758464841677773862819404355798624934681528440436141919742335051899789110783265945795945378276201096562811719121670219108261277901827297556537823556600489733946018294587824173811932372109837871693750043886960957248773276850560526482815250307815852623186348934653875439344238577053467030836021340045708167280191579184486191072267071002995602869826731159124189606736909090803318081926645366899481408966981413562972444493808252471883293745101064758148723649431415086943817971874435881482663909252077308023034304980584902630969460693379930398452720100948)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11419337352224629594287435352754014538146163779]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 68 s14 11264 (Replay.Compact.unpack 68 11264 10932066950001552720563525000259495469891008109261259551054463358849772744568077843213804207649891357868070875846482850746488153792147404959753320428017653392951846914364013082052777965793253156429169397754588633987845694396186542004052026150569233043430833275823035583069706728233488152003434678919710038411055830959751901122656760288233288512293613553)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728201215675716015693004371647778750962127653969532661025210368 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11331
  rw [show get s15 11331 = 116696714934482728201215675716015693004371647778750962127653969532661025210368 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have bit10 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728201215675716015693004371647778750962127653969532661025210368 : Nat).testBit i → i=29 ∨ i=44 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=181 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728201215675716015693004371647778750962127653969532661025210368 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728201215675716015693004371647778750962127653969532661025210368 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728201215675716015693004371647778750962127653969532661025210368 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=181 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
