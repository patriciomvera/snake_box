import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 37933755179011) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 110511187370117) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261243017)) (.fork (leaf 7379454317793297612932) (leaf 41232692764675))))) (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 42334217805837))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 1204243))) (.fork (.fork (leaf 14844950634499) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (leaf 46730922074131) (.fork (leaf 46731190509587) (leaf 46731190542357)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 117110136283269))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822122132367603810436) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (leaf 47830433718291) (.fork (leaf 47830836387863) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))))) (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (leaf 13745439023113) (.fork (leaf 18143619751945) (leaf 48930482233353)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 6789122479188201341064))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (leaf 7969822190145161576584) (.fork (leaf 1269787) (leaf 50029859676187)))) (.fork (.fork (leaf 85232590957989897410068490) (.fork (leaf 120407194820755) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 33537050976269) (leaf 85835946946058649289785356))))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))) (.fork (leaf 1302559) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 122606352326807) (.fork (leaf 122606218043535) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470673))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 53330676293663))) (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 35736342732817)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 7084274890716363292816))))) (.fork (.fork (.fork (leaf 8265006124671624773776) (.fork (leaf 1335331) (leaf 23642117529603))) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 124806046703747)))) (.fork (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 55528088969251) (leaf 55528357404707)) (.fork (leaf 24741763391493) (leaf 55528357437477))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528357404677) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (leaf 125906229436579) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (.fork (leaf 25841275035683) (leaf 56627600613411)) (.fork (leaf 56628003282983) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100616656707747) (.fork (leaf 100617059377319) (leaf 127005875314855))) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 90068884532267569981440010) (leaf 129204361715875))))) (.fork (.fork (.fork (leaf 6862972516324592599178) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131403519221927) (.fork (leaf 8781505959783715651750) (leaf 8781505959233624260750))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030849681)))) (.fork (.fork (leaf 132503030800529) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320592))) (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133602945163427))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945163411) (.fork (leaf 103916265447589) (leaf 103916265447573))) (.fork (leaf 103915996881045) (.fork (leaf 9002839869819446395028) (leaf 1499191)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 101717107974313)))) (.fork (.fork (leaf 101717107974297) (.fork (leaf 101717107875993) (leaf 101716973658265))) (.fork (.fork (leaf 1548349) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 7084401006900703232156))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298023808194401632412) (.fork (leaf 1564735) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751483038)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (leaf 96718788228420168508112928) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 125908377247941))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 57729796874311))) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 48933166964745)))) (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107668906183) (leaf 128106595147913))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 44535388921925) (leaf 59928551710733))))) (.fork (.fork (.fork (leaf 114912724082885) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62128917192721))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937))) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 63228026216531) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51133264076869) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330785989) (.fork (leaf 117112149942421) (leaf 9003002018649834406084))) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 9150593986187843141784) (leaf 51133398212635))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 53332555767837)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 1826911) (leaf 53332690034775))) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612319))))) (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051153)))) (.fork (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212113))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025212065) (.fork (leaf 123710025113761) (leaf 9445746397716005191888))) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 59930430971973) (leaf 107598678076773038304280644))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)))) (.fork (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 128108474425541))) (.fork (.fork (leaf 130307497681093) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 65427989127239)))) (.fork (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404901) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 9150666052579048063144) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 59930564976683) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 131407411962059))) (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 62129722466349))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 132507057873125) (leaf 139104396091627)))) (.fork (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 139104396091597) (leaf 139104127590605)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 62129856929895) (leaf 69826572574827))) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 140203773485231))) (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107217)) (.fork (leaf 132507192107185) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (leaf 9445818464107210014896) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332451) (.fork (leaf 7718330451) (leaf 16577896691))) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))) (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 68727329415269) (.fork (leaf 64329148571733) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775)))) (.fork (.fork (leaf 69826975260759) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 2072701))) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 139104127525053)))) (.fork (.fork (leaf 9445872513900345131228) (.fork (leaf 2089087) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743041) (leaf 70927023611969))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))) (.fork (.fork (leaf 70926084087873) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3211529) (leaf 3211535))) (.fork (.fork (leaf 3457297) (leaf 3326231)) (.fork (leaf 3424537) (leaf 3522841))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277083) (.fork (leaf 3391773) (leaf 3490077))) (.fork (leaf 3359007) (.fork (leaf 3227943) (leaf 3326247)))) (.fork (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3359023) (leaf 3244351))) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3195205))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3211591))) (.fork (leaf 3227975) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3244369)) (.fork (leaf 3293521) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3424597) (.fork (leaf 3490135) (leaf 3318163))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301))) (.fork (.fork (leaf 3457387) (leaf 3178861)) (.fork (leaf 3309933) (leaf 3211631))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3342703))) (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3252619))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3219847))) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 10200743943))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10201653272) (.fork (leaf 12080701492) (leaf 12482723847))) (.fork (leaf 12483354682) (.fork (leaf 15033491552) (leaf 16912539772)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 11275427880) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 15033524320)) (.fork (leaf 16107266160) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 16912572540) (.fork (leaf 83572547584016) (leaf 102264245534736))) (.fork (leaf 123154966773776) (.fork (leaf 86871619387416) (leaf 92369177608216)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (leaf 92369580261406) (.fork (leaf 102265185058846) (leaf 123155906297886)))) (.fork (.fork (leaf 125354929586206) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 95668786282536)) (.fork (leaf 102265856147496) (leaf 13892911144))))) (.fork (.fork (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856))) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 139649252048936) (.fork (leaf 102266258800686) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 116560312827956)) (.fork (leaf 136351522422836) (leaf 12482895930))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13893058618) (.fork (leaf 116560715481146) (leaf 123157785346106))) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026)))) (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 15033172047))) (.fork (.fork (leaf 17046683727) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 136353669906516) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.sepC 7 (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 0 [42, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)),⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 30 2 (by decide))⟩⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 39 4 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 38 1 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439812,43759407109,39464570886,43759538183,43759800328,151735020720138,362875617185803,362878838411277,433247582588942,433251877556239,59379802542098,340888606314515,464033908625428,393666775060501,94568470122519,367281180872728,376077273894937,499224186818586,57720213532,62015180829,53959954462,62015639583,178140481753121,160547220000802,195734815412259,230919187501092,178140479787045,230921334984742,195732665831463,459649822396456,477242008440873,512426380529706,442056560644139,477244156055596,512430675628077,512426378563630,398961164933269543421546544,58794086449,63089053746,55033827379,63089512500,63086891061,34536232497912903700535,178141555494968,239714204815417,459650896138298,486039175204923,521223547293756,521227842523197,521223545458750,21745864768,25503961154,29798928452,21206896710,32174977212080062009415,477245766996040,490440443531337,477245765029962,472846644777035,490439904563276,543216462696525,204533591281742,490441517404239,486042931925072,490440980271185,490440978436178,34536448719079703908435,244119770468436,261711956512853,244119231500374,525629111111767,543221297156184,512434432610393,508035312357467,239722258862173,244120305373278,525630184984671,525629647851616,525629646016609,31947657314,33021399139,31410196580,31409672293,33021464678,31947067495,31946543208,26577834090,66311589995,67385331820,65773604974,65772556399,66311000177,66310475890,66309427315,67384742004,67384217717,60941766774,56645750903,302267762492004626020765816,274910391472249,266113224183930,266113223659643,274909317206140,257312835670141,556418657849470,556418657325183,556418656276608,538822176313473,538822175264898,538817880297603,279308438048900,266113761120389,266113760596102,279307900653703,279307900129416,560817241297033,560817240772746,560817239724171,543220758712460,543216463745165,279309511921806,279308974526607,279308974002320,560818852565137,556420268658834,556420268134547,560818315169940,560818314645653,25962752060549764190503218990452887,3723878398533908715133967536281,35421856273850892062878,295012731564574974149791904,27451673835331179581603,311907879299243541086212262,23909610725211147210919,2416152745,4026765483,6174249132,10469216429,36780085423,38390698161,40538181811,44833149109,4026896567,7248122041,11543089339,37853958333,38390829247,41612054721,45907022019,402469848453316,398071264547013,398071264022726,402469311058119,402469310533832,391704363136410020340699337,391706724319651455163306186,31289353326164871090379,33650536567599693697228,394124871286943072905269453,33945864629959086248142,191337842970831,200133935993040,186939257491665,200134472863954,472847183614163,481643276636372,468448598134997,481643813507286,472846644646103,481642737668312,235322603573465,222127925072090,508035851194587,516831944216796,503637265715421,516831405248734,25962752060549764190503219527389408,2476177510334501902959958921443,257527913381994995692802279,2079954478262363281442927644904,3179184782133857213496648732907,110876397805,114094936302,461828554846805744978694384,473913975381508598435877105,2476177510334555939557612818674,494455678061052546466844916,2535607095586705494856107430133,22068380863841420033864592079065334,295012731600610359648588024,116243075321,291385511383846930658562299,461828554846805749273661693,278084965896596592349352191,2228553225847193157073919119617,31288614639056880046339,3268312835528038054057002471685,291386101679666085457367303,2416750342639168027681126224136,102286266633,113023684874,28042366043830084112653,229723062631056051436032270,478750269027835068952154387,3819501137640591637,295004909280271238586568984,2525627403204806843238224007450,162185370026511246986551563982979010843,113022505244,470287788290532664729211167,470277161668759962972721441,67797605706495997883648211980384342309,309522645683378482124132646,2416744297419774144189433155879,24015571433298488652639064568369448,27009186215327559356713,105505788202,3723877189608053071708579172652,111948763438,309522645611327497235796273,37783526058004213338420,111950074165,309522645737421677652578614,3525797111177821447951515521335,295012731672674566863458616,3723878399419406515654096589113,308303240906033340366393659,1881880445346907620353327534396,2515715411848028972333639930177,34536232493505190302021,2535609513438380695724521132359,2436495720376259463441191571784,37634654943360616010059,114094805324,2535609513438380711117683921229,309522645683349892941975886,295011697718145550341771599,302266581756288516842918224,309522645611314291016175953,37193104116044647141718,25962752060549764298607202233389400,36602664210315653419354,30830530399284500837764638853992795,3773395991840173693417729036636,70456386216624323759461067773664432480,23041728506159402222755218484400481,111946928482,115170382179,2436495720376259463445487063396,461828554846790351815905638,3367340786149004507199608328551,30992789678531565930457468298039657,101210689900,479958604479581744309408110,400169500385016218778800495,70457359891139638563532955323616924018,110873776499,3733781910583005487027845075316,308312981777792938081489269,114097164662,4209150892753042071183292895607,115168153976,696978715322273227601225813210044405649792,3723877189608053071699988222339,3723878398533908723922275438981,3723878398533908688737902825863,2436495720376259463445486866825,30506011840789780536692826153062794,25962752021863695313052498836361611,2436488466673677724694029635980,102821302669,696982703330828645146361929322973008728465,25962752089563983969367094224261523,213351479155282403686396023352931914139,30506011840789780536712618435154332,25962752096817538850997489246409118,111947452831,3179160593728676871368181158305,113021063586,257527470516024240295743907,2476177510334501825987165655460,114094018981,113020539302,110873252263,109799772584,251480184924657298249781673,30506011840789780320504639868670378,2416716485041508486718147039659,249922448552422044946299815446302036399,1822468994867658184605565194672,24015571418791378817272311907094962,24015403004543193405155310282772915,3723878399419406482655862362548,2436488466673677744486849548725,2773151323824055724554484060598,116241764791,30506011840787714231125196656087480,23041728506159402222755220095013305,305893801864919384413311419,2505873560773080497867812835774,34831632655246777520576,1328621887211119427156409812913184659280324,111949287877,297428516934256594264887751,287123632921345234632269049637967237578,2436545287220325404174139560395,30830530401702795198825277953577420,84415795448678549124482310457865507278,32470161148251430588880,99063206353,696973397761173752458366480077895551160787,25962752021863695096846731642180052,2047375332365407684828060050179816663683543,84415795448678549124518348053125009880,454574999821002989960434139,37192743583977506771422,3783299521304906568672933286367,10304662526724178028491843487175136,696978714916565614411619260658350283690473,696978714916565614411619260651752140181994,2456363213788789816722162225644,696981374021653712682104382214966485324282,696978714916565619247766071659951260045820,2436495720376259463439580762621,302267467254038449236808191]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 634920025218086634279890737661665298714303334060013918617354852195490577882601224778751743900710899348474215187260863447780681576000215600425366206108045461510001816465138244070162733476362723067652854278195796108876807299804872709486418935771449566454480293313347204146766442155963295655322346751340347977959007697889309375786789794303810625100213840592572377586261266121569316609604126185698063917264728985864876948040091008719134474782207673444112273732410897567054683643230238086902570158087662096213891530000561225258010341862702757745453977382224037859353542258192762626569214259187763860256357283631491173116513647042605069018555660557206551493793170253296780611274465289884190114755526568195572763251376053119005568753272244691534335444668875185962686855634164782176737424623405722494613257797123269175788903031273446150948129240614394254923385790754000517698467144126667638053924055651051651689462020716300728721385178759015341974109495894243588496339812538827989001836930856848030296752252036467565461298436437155076831722396144994721413797412297438656006997756100585774565808269285360776721673303764483857270389483825994880393549371926015814598228591008222498540561980886087227548133620127488285607102846081357171161921384680121550715461408585799949526710645950130694254526381369139412244083277937894984869579774670210423311212056283160955332568528491576435913185065401413160836225334630087708377547547386255315541938270828043202587697607851838638018623261520615904073957932558490817562074158154176343745741316916122728036020791977400553728358557327657470927366692018676132353271724903791813643754390805763154055109879617554924363989279187685868928760096669625343948140758992704963643555415027725252516868187511500411166692707450342450642442840617013456319909765431452185960875626022504172855375152209481381825052898649164871907379902669377671174693798091715205428971539374289767072278287875560730245782011506223746867788158462326316858780383313249465033007050362242059068173709661247387209280169070593427067902562861857475651031414624095124073722837663093484375593249552312896212840529057253114209936741943562320708931154502865365668630921828619124383800820912082011934408486100564671764871287125723252849708820615006290287589612822604135812566611700294847140094247119287443550983137953688782869424097306414952075524274415593375255532763917015261795375104458847801307587869321750308289038074001681369615930525751408095935006490731418929490850790944066334496416490464748054896426045813279673799790455843099379751606700330356681997480830727874084098003467927701781782602532814089291338084725878119317493218982024775071880595439809975379514374328808872258429657897414720285037787077397425235656057768876984834043377932421890373953562946106482416884460878525244645081576143897040764920886205264858717746558826287193584617145094568601851140396253938311985047476748436119475704307573363348767364943179045657860941279202710013489366352174851256805167124853460337364181502910987720777686278438129671159662440646275559168128033085202786652616182614642192563863426183278454199672755247928904505550457231660175751417024132467003464295620960691195420892677133497840858566262058754941396363716956608047459645970041680214653327838494341878763178379599891271831215501621005017798482409665176133199654186986962009976263980771771536010910227126004715560853901172834682990804179107927667348916272992148369826590331882871083884478076418775835708220485243009831293990941663404712333944561342146520719569782875056972655628004774240535135834025390821679308747488453590753435317260421411825655244892263199693093523021015624593182319553118525335395136681578608393992464243068929055194616202254123411558618011484818734447729484689653146177184254292809517767070871281926882190659231571782919271480329191719968902291001741923477713613726492612875454465292767914416887066424141951850932025759912592826133965784587066222231989901441564346593976347733267003122415989381468557931379362223385855930373725185438630416048183966028633617575986145852297059929352714028125907922105227048493717278048736603782924981550215971419498228694011447292432666936892805961556446865905212463493959392435803207945341210767645432893008984341921964152186160228942450738070530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [307094608108371947339878912,20284846164662158320711406885868037,23909718829193849737735,33059484033738884518409,32321614270791040504332,304676756469138290944414221,256314707179050564649095694,25962752079892577412450068075024912,2436488466673677744489534001681,37191554706249824997907,32026394321216353145368,30506011840789780320504635842138651,25962752021863695313052498836492828,680637185043761743939122031412482794525213,304684728561435151883964958,33060384698677232177696,2515763782460643935792207303206,2515783127635229241674271887911,278084522940507657128972840,2218658173032152669816417489449,2387030109256474011974443536938,2515764992124405432543969350187,2278072040624558996555669770796,2387030107042360282587636503087,85080409446555291025279223808734007857,32174472690159777059378,30108185147923100734003,27451601799733551108661,33945143970446965805622,27451890065298370400824,34535655962384952005177,29517817271173190390330,31583672463447323906619,406215605132538870822867516,340930363831959589640278589,442485446296811935570006590,360275538129070279925764671,336094070185633119124132417,319167042423459685991584322,355439244482743809409618499,406213243949297436000260676,297422908529495076428681797,279289906697023172663087687,19554540751508868847479372302324307,297423793973223807016079957,35049271596843900279592537636475479,454574852247050402700890713,493256788495342665231176282,493257378863210619048628827,4248752881947676631531862561375,475112864947218479671546465,475123491568991181428036195,106578547300,106579530341,484794898125908214825685607,108727407208,109799248489,109799903850,282920816586834130061038188,282920816586834126302941805,282920816586834134356005486,282920816586834128987296367,282920816586834136503489136,34536232493510022730353,2377127796244516961926984307314,2456355958758781299522675741299,2495970040015913468320521458292,2317687329479345204455103271541,30255578934535570723446,34682797512225863111287,4863988760683451002,27451890034504525222525,27451601773342047933056,309522645737428285192540802,32470161148247404024454,20284796639806441709963896967467658,1198451700629332496592531133070,2505885652097600298778958631567,295012731564541987458781842,305893801810869576514278037,295012731618624756815860375,2416750342639167902335458448024,249922448552422044946299815446302200473,20528145930086162714462847375250075,454588134028921648417870492,2436534410725430145565474787998,3819512132756705952,308312981777792936201654947,256319725251937743998358181,302267467019816075650634410,2416739461273719753907621892782,27156778182317086839472,1881891329073773311748234580658,2436525944407211570107343934132,295012731564508993519981237,2436488466673677744489534296758,270826835087190140470203066,1388519560130853821529954436256943968490171,3723869935315049428410483610300,3723878398533656513547049145023,24339961177118137820708011818652353,2416745504574418062178744144578,29856974723800044570495395517993668,279289906678997778231399110,2218658173474874527585446728391,3921925832277013384419533460169,36306615475246240862923,305890702469599640033039052,357857391305911442713318096,10223433859156517706547049635320530,2287986436843855914930518725331,3733781917667456045622029193947,2307797108824817486477393728221,4107742508908417758,295011108088942715088802528,2218658173031648205083621790434,309522645467177120492655332,309522645611320900167078629,37045314008291889779433,295012731672674566862410474,32911838036754411623147,2337507670653596706381431476973,276877220776704463463420657,275662538654002191240336115,164844069486232948137899918192171684597,36455018197933184127736,298634195586411921426682618,224885882604043194320360187,25962752096817538851017280992875261,3179184781248089192591434486526,1252380688142539816928142846339031072838399,10973219009725551691247519321390875691485827840,297428959638095568348844803,10304662541236600580203819610641157,295010370201167567220511494,309522645467170511610942217,309522645683378491520422668,291386101679666080086037262,295009779833293012843762448,259947093583189105867264786,276876482852898333780480787,2218654543006877775699351737109,229723062631075845329589018,2436487257009826217531498337052,25962752060549764298589608973472541,3423140386208715552,32617194547928806298401,2416735832577565334785567101730,2278081712621411723947773072163,222466703393909317098967845,32617663014660034663206,67798741600669224645452894423341994792,3723877189608053051911195857707,35273525729731649311533,36602664199304428950320,2357317124706043034587751715633,33059303711606328693555,270830820106540948193809205,3763491271455481086042254512952,28558900518836120726619945607926586,1842250647316016467262979248956,2535609513438380704522493203262,276876482852898334854222655,2416735833167915194939288621888,20528215254729396253992505972134721,4288379048182855850182652728130,24015403015424706445376282373133124,25962742157029450015565003040396101,3819512132757787464,18662085000253069805372891507528523,2505877189469289026185352975181,2535573241236087292592080786254,212694653870081251430629978591428776786,302267762492004611255800660,5040545601560716992998840440027482803316921173,2515783127635283284869800334166,74445774203715786664649797383481398107,257528356446190115056554844,272040779520321841877619555,3723878398533872664338930373477,37783490022612004639592,67797524626382444011397843746247807850,3367337155682124784364033807212,22717170344465970757331703403484014,2505882025615091113713096004464,297422908529501671079777137,3723878398533818623342425707378,34978125583382422360948,116933333724597178116238984825139495062121455850360,3169263123504034417097611055994,243021246520722781740602236,34481304688683962324103680413307775,196735561181581219042491285537764316040,3723878398533818590357076349834,37634654943364911502221,35422018535405181604751,2297888753102746234897924625296,299846662153929443692811153,2525689065948707451321907483539,47815762257045511869332,276876482798848542256010133,295004614078322860752016278,276871021877967608932832151,291385954105702490733384602,2535609513881102575493447619483,459410555597559907776631708,259946208121428378947195807,513811036672437910421017504,279289021235282238562309025,454574999820965605759783842,1267801733813949090692437676963,3367343204443599790203704841124,3525793483957514632296224035749,2971186667866548685143282324390,2812711000024906160495431029671,1049896472307865294177635111848,132938216052066400712746562924914217899,3783298311641415384663353430956,2812711000024906160493820416941,2990941722028486155076035449774,9817805478959668766838805465535407,10142403264408420234480365308220336,1263270388498007776488519175250531074249649,10304702164991035931339861804749746,84415876746671973370733302711711667123,85080409535713575534448336886492697524,249923746626636680276808676727407645621,85080409535713576568276696927619388342,80427868191265308566993721445680714679,236630168396478300087043061359214990264,249922448552422045979533735536020296633,2047375332365407684828060050250197219021754,1017711554404873293105251045721857102048736365873599419,305890702577699229794440124,23041728506159402204740819974919101,15091925293661563170064883855922113,168827047389977968272332461180676117448,3179183572322485750752964514761,691534197289090749127813928426111381803979,2773168248785530329362929554380,2416744297419774144188359545805,691534197289090745501036469582223857685454,2228535088418015971499210838992,37488252056408372057062,461847149182795861154796520,2268180609716298327384800433129,19797899940475415222563374520636394,35420775183421598503915,1225140153967443603814580391070587830408172,430393531643407235837727726,19797890041790804217986280237175793,224885882910287967639081971,14929596692195906993152298375091188,3783299521305050719057461842934,37340209683300512240632,2535609513438380704520614155257,299849025319003227543573498,309522645611292308568740859,276871169560024181851689980,24339485790008722218605243905119229,25962752096817538851017276697383934,307103758846479366679991295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2104734159520491721322700100835757702303495317903680109890329619056904763388522758360486045352435708839374425157971319164638688744534481664055650259815353484362500827119004920679216884766490925672626724143878920845140821995577092864413955140437244215002724584734849081438810526504034026807743623296865079461326105070321033276473847980899202738789550366345237987587070872990627244611077526274809927326471549759489315890188118041256222652813235272737069212217294430036150548895690498370234181402668960790027660975467607571968941339922497051183988136012011957449733420553342283113654729476175226319543533582705345617438942483880942190546137256814780600008284927547941538890934874572461214138927807972772835035607694231286046269553518784509208300986116310930184925496477882235650079056734948012911769075232949029251318990725989554858377975274599110835484641669640493125976934644481993157682883593953722721896961099964359685175468829830939964877746990674002196318113780836303696722464332868449674059288363642366187981887455769671749662203964357643801971193154531588567561258411467727865476547224460744088868117536381159412680372527274363010410132765669438427110518410630650838851171656991698625833865366336857341997999293186009413962282325970781341662935333171001924772919040776301788440676315819482223288271326730124293606765082541719254958592805160174632022688585005354837366094539185627370060197269973536236974609431452904612916746968066177576421292547346084103039107491036136687605823830282648726334994598283317256422878018899781043155484629852798774757926814462285445094497190377939807882742622675257683123892527380828010231159128417858785763205681592446537371748864216701678521362402860339412464722735172993233199358128391488266233294155999157883533826816542578159127226067697745985623946373997996863454093129296992143856665106040627204150872660124764600833555397187003867748963581197426917288548152528229769525962600408068408766477075935720731986398617947813754129274316929657475746655084247150379292174792266474562393342590061942614071381894317652548852273519186522826833796698372436850814383648041804762403843114883800483342412681361365686936773787911546304543765355088059750682281417828099884992671725689025864157327135334607077672334606787962893971609786632464546408881230321613982688469604635286021546065211070890196469475971732107423106627956882147224574047886176906837573240869766614670386940092294789045472235012763815009814639440497691116324221806380440220495903723600672837492969460695153149036100713813838427650241729082612631758174838021889223473873690327232012540756666922855346670885680532116227742470782011388028222716736305741369373968389089560641649636234406035539774882227765573263721050302469727830939881941150828725071083152247014232469656183418554321192593729665425179893533418557285174127678251327960367547574992285608218049063751288338888442284433788280594580641812370764795482185596563999423169646390954775128747718643139898711546791350652571308280068347741493222699423354244477048045268925917342235750249619231440151250236952972873311069010244169124629806053190713096573994491821943934085627461634419313450660403896077315859794835027460304065314241676569437585579734998761925373123186802986709247991555515567974642492028630996120862655045058912234376554796031496444443213650323560413363109358965935680198056458949786822648648595655186334782191129038997814234400227061696492060539503938698924114124726949209011443554332975860748643125908432106750526171341786483642406652898051737737051856672535234221249329584671782040400082285253530217203950409097529020979206649994635176105732630907072307194282108606676162672708193106320487547257749353671679553278334794904072652532588811834097948462178646812068609191659967963003193566070324727260356143241564274225011605685158590509486953757099893814704805076806984639540354790008393176473591316998815493652249500923150779246853886412060957953042453887439348523526889795810108623019155531426567375015225582311495747891634981684280564600348694514820957556187295426685980736323367783255055084505339757939007049654758292576164354756037432826235092790238771330161862509950)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37488252021223999968259,23319422911065019683851,163512407106055497606972960848680129548,291385954105731089848112144,275658405358227417025254418,297422760703314519340651543,1393966071762472687780312526587237726491674,309522350535468914121020446,276871169560024183193867295,162184639830051325739460424228714714144,37340732067864687481890,20284846164652564932834603175613477,28558900518836120726630940724335655,36601366995458328400940,36602664190497865634862,224881454268557395223286834,284129004662733820374684724,3723878398533872686337485444151,3644650234838854613822638232634,309522645737417289002292283,3525789855851890215112350798911,8296454392569846322438248365644661419361375298,33183864269119844028473760716887109,3783299521305122741461758972999,295010370147117773816501324,19797969284462789789188843414656079,305892768649057673128711248,20528254874854692134321496591766609,3723878398533530359980925162578,305892768721132859352683604,20528175646692177383432405907215446,20528254874855282574247043373274200,1393965406418209002295562785208415125574745,1012748121562419363268428543039043153302619,3892308352275585684643925595228,3852694271018453515847153620061,4040861164074389980213006898270,3922018920302993473822690972767,3852694278103012178428340016225,3892308359360144347225111991394,4050764677304114359831013495907,32129178998750523526055038532621412,1012750780342929491594304355894836433392741,1012750781316604006905566364672278699119718,8337332507940439194629334982414334295553946942790873257063,1012748121481339249711014661959029230802024,8296557851038435570395226319456631559716803689,295009779797226828402889835,84415795379334564111387180996718662764,24015492194255641885658020816917617,1198462580961709028253224440947,233954512812614967934271099628589651060,3218868970904338815098802017400,2386991416988733892787251745917,4040782583748739252703300097153,2535592586410618531096072557698,28558900518836120564490359022720132,309522645683327902709421189,26043881727983313431868122499683465,162184315222353895374032518914072777867,170161711735153546822488322528562189454,309522645737393088470422674,21419224899776784545533710540346515,2535607091896906265157354624148,309522350427382523064325273,309522645611279106643563674,8296873676944087105293304645836373433143694491,31436566948994058130593,29856974723800044570495393638945954,212792345033652725940262051,4960936276317478023962090901825756041856603560811536332049338308170919,37635645818847963878569,27452052210247781717162,37193103907133142897836,18662045389798737994230948087796910,696967412583883564673603673563082477540527,24096770406034376672897843399365811,475120244689819433395426484,304674101705382887438455990,3525793483219698919139366245560,156867727846897155285619790820482553020,299841054757941240663938238,10304672454430092307594128318239935,31436548934595548845249,30992789678531565876379096182625476,270826833519922070271464649,307094610071945784262989002,297423793973223808626889940,20122586822542685313593388487677142,297422760919513692418053336,2525653999425120090561107465434,37783526016212301485278,2535592584787088897419703751903,18256347675284002096995674394072289,309522645521220304209155301,31436512846421143688422,31731696813386354169064,37340155633507915404521,309522645737428272843035882,33208012896797813871851,34831578539479455077612,151133585719689195734471917,272037974534283957713114350,295004613916182279050859760,285340291827831633759868145,425564321925098646422983922,154207811095947004944420293840526447859,2931588309728621241824291493109,3723869934872273547237672097014,152878501970524879996111185098219263223,10304672454427731124352693495108856,10385792179652536075982462998844665,9817805478960702433045069677335802,9817855003816565987181850761925883,10304702158946406058651975116920060,9817716331555491848114816317953277,658855790409771905004532527396740156855550,18256159475756885799462535100699904,10749993767720333281171622076746820281714939139,2476177510334555939558418126086,32321992601750800536842,19797979183146072394007623774639371,11419364609377805867747980109336487961275733260,15091925242877529125150101613581581,696978714916565619242009948898823781750032,696982703249649508479343382827343434716437,80427868191265308566957683848541902104,3723878398533872721526152500506,295005056854223827994547484,222469359995307095705195806,2525699947904505627032187016484,24340010752750362258767647353640230,16227769958958160909168288026400046,149553241461017148740405566335319086389,2525695110135119783458046678326,257528356446190116398077239,183777976041308259002783032,67964554383927528612991329914374994784081460467001,85373144688158670230737647015703261541367470354857971115300154,3783299521305122776650426029372,1306838495002627783661404677102453683688768,224884997052241263862781288,232141652194122239212688747,166172810664551530611130819777478333807,304677644146914148392277419,27941612561169772369095146253039619541272011840654694336089268121924179455]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 134275275845328189805448928120143679608608965190477308662803382538068900801001266346486647081114828420666382793462940805426636476719756422298100239903064490848692050531405183981672772743472244037075416870348014056436799198959564685344104311579919695530555209742985126543353988645760190633051953572986941785614979779399749849581298126458467545578082382576530180287372275363271667395573895683612398744328399355677947870683661701433513105099002091385452268412072893307252175800026558580396309315750982508979920155739389824709006769615062586322950985134426957989879888395348580671602161426849432494481920257898305782478297622257028007962120281747849408746981003028448033260917602230598503331960690267964230191791548717876389882841590859002007124896253928275877459274027455538870887535093315852458161325870685258724052176432632900976511942822908372394255109889921209499161835568487870116520878558531467287772381490249100009061275667240023772084465066153930592047706035271954299662012852986832142200919630962175807559070124708761478544275586175082609553426776183957143395938495679837760803726010391573128903321274189028477469787022877652265882875155399007586245447096279060703175958148405597634206429510515981090528105841526932066732198638772729942338752966353901033313002464539070584656295859538404683352225585406830791035324258515454927439905308325092040763410258959530174189550974387932045088994898728299327500951722986456502183150504365338175941489727046343478982213080851832886420388111353120241903173051876199114415674377372926277224836019077511519912244494070680811144401996710391717195048184421563998739211639953677967180093677656889222012624494870956108589108858182268467074204272186106734255390344905574455595063607682580147683709881480853527683933310049039469471179602914953389674187198906994683033929708065211745880332366445408202302353160597521340680553717547398478930767897875892119596925529932540146015922094286679670242008620854246131869782761221978879454385218848722347934574220656406345909098935597174083434312799834507316266858167039924295592832905512624725685357952793548320853986524857136874727612398196722494802778078719597667134068480952215137075702178001717476595843823565412947118751191231525731048297325345878652478841698430283080203266051818499119074652393543131535888516973536400343158554461378189509333053745758012976773374024460633628560336684991295197782336422164886589850077437586975348597596833959352276991908487068166231854011371787499673760647292864544325462620297809271671893474901695931621994954869466825854923311888344831278728729407518806568374580833927767365049996414592131829709622162898731358810322238739487896427031891759650518707855193048977152400866870041958701758312949536350418143820516396108842773019856991999227844880917452903978902491396154574564617337244016725234513989322973361694172353213224354067350264044592061040753569494687977642913641826792181822112893202012360635551928627216129564029950689782953803232685452398674080720574969520537973415071292549588431643363304198441120899519691166326996159909212913294144653582158159576672085242978431252717912220959274643999292736239810554762963689137966606648880925419850184056361910348654819529434705604133426637739413258572362920826631985653310973178657738632783929246151364415649313968871405136461822544318934074538924853002599574930259511255483605931884644137646938426699485331359797767499944738795711528679692766793040378702254701821621702690220986610607573186235601851365905037934110578484264059489356616082390503471484718613560031432939219647445259821226641405019616351163182720942552393877584105702141)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [299841055046171616815650309,222469359995293901565761030,90621666029809727308739398238666076919769062086151,2228553225847589487036609435146,116931460777835049043354495089349870057464741664268,23041411559657060870804414530983437,2505862679259589916954194646543,19797929608717460338546900405556755,2535607095586705468465411954196,23041778053987071111786897221490198,305893801810869588326651416,20771693327044077426245814973634077,10304702164991035066639934303802910,24340010744287881575528233358890528,276877220794718876200474145,3723878398533656513543022614051,166173459780906356629642006788687599145,3723878398533818643129607951916,425574947808184233476789805,37783526051396674098735,23319422840687685441075,766340952224539365769716726627441752483930437072623208,152214456206952561939174475619861993103,6277865080625611973750523123207326497597902564578246956719,308310325320554328553395889,20446986576275353113503257386096307,304677644146914148392277684,19797969280834093634738913020614350,212694654236540526576022376203923920594,8444842391718434953766556312451880213239109097767275881506871364291797181193458303360599491122927,696978714916436845672630346131976739395313,11374757677786755202008910901901701267931207419,102316087614380915584058037888102841990663971313409,2582563900855975161191991953924486322848524168399478354079720192535552171113053237219444273283803234737914617635141326738,2582563900855975161191991953924486322848524168399478354074783678863588552986588329713643471563355820012803729971722622880,15543241089070563177763537834730874355049541722951399695450180115954288726815307241468,9991762963851001557143890328072651685065824255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 865989774136254191506705453388803116479503428398969472670091986794747342890011663841015237303865403705475187337831663068213636027298946121712599001477503172411042611911805347767091895197748725782912110907637543476701131613499125564384871859175573010674022981436968378478471909580991982794273328466408781205992355233742549387262264760898188246530888907537359290657341527659293405343770632487552651501596208424670200828871953495463110851611696311296500147977395862476507013128913498008561170844879599076714842660236257888944754499193087609207900283258746465129619718250631721234351072312201987205667175399616744959373117073938005285749353096520688966379246983948442343184296023188057021681881814107234348178428285687891653316865398970247735997663956487889536581169127537081470276907720674960631975121049695882638405025696674000120872484758776763379364052463997159861296771090070819933584629222053194058007892718334215898057414309988774981032150180843127594178385031057363029670284325545313037858288859638474080857714148032776945274312001644166295379853164343246416788824337673041440285808098438694115825335327796736389498679411106035319105081566399104968434611269613278055431533245266535380278859285651404616286343107665006951769666290233362428649527747947373292790915115493899519230857042194331504292853954646373699649794318270094978054835602837797453492983956701299539775315840878324918632187318527332481021319776797367881737115669089741641785693862727741377971899182958135617106083030673499018336299287620694041639086174026578520095498098869389725659411530900396949342333588630931848637628398758987421677646189291489031202877272248838097169821332065923358759648984470615117538595310277649281772882113141205967444610504750303011049887043661831870927952332661784248197005424869853634902681584966226925801065098016189951705640805158614358094493536986897516031114182852423396022199035362658122071031179001248308200921570157350053517995657142426081385863808923741260450448081960146869304141459359903406767419698590715982771960653170203145022891287755904038832713758628975495689935941136846368427097216242649038234662742022568419918978299007355209896899544671036567005334806503867801622324277927705906985650356798134297282786880850292856466248191328382062618672725747075372657072044532306125977569122092714134303791831340351449268744376852397592371581674836544607030661178762111212694831668244301611512561693882365754597429006786983666190686299303848703515928474097858932892675014653788454761948785353375639192234745337200241809032976254223490290728729951535351379106500881881033710043327312110440171163223894246536514276596671427745117628343905021995663991913894350708655983330701404688797742215668042059118452149450386121198239228233769406199546438921949766641231623249792334384748954373529147953447013763457069659530185294170548226142756748345216455195786172079348830299220789814672857400648690707056413992089091500971825687141088034319085873232107181)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [421300393905906563154625946630276442021830411827592326632600148027,24096701071720770134685415650760827,3451292826877701492844989013256062940183320134164832046064933645752706,1065671462589152694146249770620076824240786870096927116,29856974723799896996555999982033309,559508913643368110712998241869104226996922555486999345560027273636,29856974723799454148540266781776294,24015403025096113056336511836658087,1823222454583921956144424902683379767107276313421701397584867087026094523254872572,10519935410703087811872212999006382918729958021464194718207]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1842021346716572502377804784137486932947783837934456369126960253186623847537977471903805266797170763702437616924808484863717873042853985692154948162108725308295771735221033258097959022621285247096949196124487601705840707907527116640283260667078395193517761196233014984598779084038153832284183900975289488885811971327462217414587060824828395284255335402761107425423387792046720443740237095409958366300195275749610307396329067916173943353219301259747780639106418356831812461224472973804706553283493939910463024130550411663307372178060686259585052599834695200711207131360285994351579233382273162270905997229113698361159426921428575906927297895658605730679967523518813271101417335815201518775823260238359304674550538476973302770755047654895325164379570969202424350970938175870584160723337442928557512656032356522544742421822472167935253404448078834183856986211367004882245612029528034650061932064877210993028570387530598104990077747076500180008899575087002867981213323047451753436687645841751015602105670162557519021195538936087797030467919640530192156391685449001921438999395613514125510954603461249372437378616846072936946734650428644752502020267832032271823255830170287963417215609049860144678609750379321904891827842017130716870661357558599396926352073659417491169185604447105944161171531967264823966529313052693813434550938417869075646750141269393996153123250968590803589222624414919460076511849823061764186094492806817146135030256219061385790371117933578074976072185449748384202677614799496425887010753390876948811259143091661252389507702511988535473464779953895310090247973918201114916430516793020494163986165249925507090643460897321885040651905003460506841582078548096527957903990184810415377411237025677338438188436136335311956274197345415922625739479850987111657176100598901688546773620393778857472723384213227730425262082701073380057689503556985522867203060817897011702734160633356844658738928360265984223118637685901324024881853112761694577233994303298737889742626274287216106951690686106064462621072927754518448138685369428565802824139976173151329046982759601854337057962597719201026873700030339382518529485028689311841942161052001375002890632836484431589105333444475775926180935703814450073734305690977293800941071804084751548307055217030495568883782311357631612653133074714259497002390915773540086192347972586826053345470201819633175822786694174112991327261534030090638558518050952531671534754010098788957339895152321628864885502137559465977300839145104595322514372643200117840357256560450324645441294187842926341309030743029702909156429489175978370677298190532298769120443089721043636761088491676729800274413931170601531776275284399002120234175864499613610102399847989497782117916616423231195215220277416253682756264571707085781033449824487799231760197402887974063236349333024750708669890732294039163382866236152419769665664)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1238086335986581322532868070116,51428270740467109760086175125766167235352763379154357771475687,33945342142024709741289,12489680591534613516787882594708682994537503475,3723878399419406447471489751796,2505867516734332337680407632629,163513137213380107181409969754568465147,766335836433808616182557345210467535183934344572705536,25962752096817538851017276697516802,1284127959085864535948227415447436523768090393555311368,3723869934872201469844639750924,276871021986040802896419601,25962682755250377431154673724070674,11330118039870736900258375333520554983353326357,2832676409492885720763023694615,304677644146914148392278808,30107896884559181421337,27451890063096927394586,232139881090491989481659163,290170534095339424681728796,232141652194122239212690205,475135296908640830644951841,494478110022474897440250658,35273525729731376749347,35422018535405177445157,304677644146914148392278822,4050764681289043460507050875688,304677644146914148392278826,34977837320018503047979,1306838495002627783660961901197088123165485,36602159508052907957039,152878501970524884423383805984040098608,19797454239743702809986264134228786,93547434880005701972148050872552401530547420437301,1393958759223435822679073894143108028832568,493269184995608166389324601,479971000979847245467556667,493269185067674557594016572,470299594494996603274599229,15091162641593873603720533023464255,124235935627526628891070684188364080636504595110721,123626479821571476327295690369184963395,123626804241088722685120158351370132292,4040861166288269535616014555973,123627291226918528204793380541644086086,123625506028192159301242047457885559626,2416734624242149630103517403980,25680894312502955252558,35340365616918116086464496291765274344312039908691289182712011951841385301,418007978131979170153421018503749659157831511435745700164815199068,1306811909793575936778435685083664482736989,84415795537810231953065727845861858142,696970071039894946382862043457019874253665,162184639830034396645680959728705968995,232141652194069454333057895,295012731564574978445974376,37340443892466804988778,26043812382788046351577120617667440,279812878904908067903166835543838956403,9220049944960179226969761774336381341048323611157451250552,1065687541694022541224240263252634611011248586190625665,2129510768263911259776335059842,3783299521305050683868794788739,24339891873029890508270741239012229,278084522940507660618636166,278084522940507656860539783,278084522940507664913603464,33945864616761186130826,33797732176031713467275,31879811257309774584716,31436548934596890368909,302267762221753456221330318,454573966659204268369419151,309522350535453520957971345,1257893372483076767402978745234,2337507670063300966395765463955,9817855003816565987177447614847892,10304662541237634246401288803163029,85080409535713576567628167586161630102,30505942512520507894598563736066967,2387030107042360282592199908249,1312271049334613003243416990611792205781914,34387865826016434920348,10304702164991035156711926851214237,20528066697087207301967580558597025,36454369578419421518755,305892030635161947978439589,123626479682919774075639802924196043699,526611278130550038057896533786091262667875342546809530477462690745,229802316499232858486613491159178009004843777774572941146240213953852725795823,1393964740830546484748200146594835812129791]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9823831688902218526119321090297219303131729230384208492375457216901446847555756993970702031642759643173166742044148417587782547562599305315774196962150810654697549663149042522847185868582075042136584570982570846181568721957287147043064990903693328620442032664567344472803396033315359335267627622441951533847129416047309303198320602711061171112156306990356851342848589470662119425147992033570689216611756526039821734569715936788991390675154593529056324393437328329785972171646972965414504985886361902636213638517425102312378371786236474669756514529964955728854519741061138939522534747974443425342124261695101777603180249978961347224036568381208897435726968349936246173480629226702344468549902622381411721533565490113318514365844256383257887732921650697468187005402372473901901431097913259461550433940244817528019554827706065787023971907538990906854537970156646265691612523696924997177963617753354012070387051905067668707904246145744921946297956145767653195907648444719582231268068152062500426958631703664026936496640632368586768351258390029839436564219859733802055575739437006630282974482591756646729341571212810955769528479191314766195022247784721544840311667853460649990675809773258573322432778011833044897480903161927305518394649351091277486658287206462312873892149693163246764339782300075979211180639461121464839122432115153975809273863516107193815066886813222914181902709364075931832617357967321236434691851228860568789551065918804711690430078770374602553546238746285741294877391507203277701137741248316639610231253511414690248400645070789097002411614968310841117445608964019677593851305060149582060271272795022096376961973894181649583173456511958754333077231986110328184914693682766479133117730366969093453248074168677034453734152210502871975480827823174894539712113721921749339774948307587887066543726623939581664237719451127635493921716411720500130182221801900629546789682999471568971819400804164241368670972479398361461956469692394714303179525358347262580709992534122925303266653583327643200101693147517148240436215089831596754151155924270243811898998839734519786098584689114314100522510723212042300557810654646951853758187312357954346028233313909268709119405638033085684169962433272291079353330062573772140377770634926259428246121026389534788442311402713170949442424286637559746152824510587476671500586201390348233678962737129366485685935950517285191451730640718626934181508142095062375687904983444246123554333182844873492314516283079261644452274768238629413700037656358505986300973538250516601649676781765642763249203234145368671021990972094241257782893028664298288373141933792050128222281665317532013949918105701273509495964319865792278851776665773092404108007430293592879776607233757581213082547607379127329856565811913591416133967732281730307720773112154822795940324870236226896583811083662199633013562339141699636596465122437828185779969038520849670725682619541465888149637794366617507397444540632556041730564890961768567698108699779103156556198804271331201127184658544214475206940975854402989039029483378755248281940913878431640992753928874346040811998648451747360908115416506328639658923498070532103863846662241925096965013291092117656680152953408352651039424676876973966410370374979949)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [31731660751601301822480,766340586670990878754518546505901935644307758237162519,36602375933722696129562,156867484329234935945318383597437918238,33945864616761186130977,309520579377813059704200238,276871464707900769067408434,305892030851352330064141370,224886916378535984059194438,19554085133958805962321487311215816,305893801954967176964021455,305893801810869579735669968,6277844128170578299228558326737419377600176925086304869728,34536232493510022733153,20771693319792145966167121294957922,2080055731869835063316160683557780145872229,406220475631431680130293094,1393956765138023519500501265801823294070121,2278081712621916259061392547178,1143453310478727458087399479262296557104146354028748140,305893211515041630182514029,309522645683385090199985519,5709682305021128614982271691762444252172262768,25962128094038380723412692691295601,2317700629729882789381658189170,2268163682245814274199385873779,2505873561068372577633028611445,3644650234838872595242509933943,160187065417390538590911563473922891141,10749971988319541166169028369771206611627220359,162180907411067912547841257440882269581,10884075909322843356353104341301367026036317588,28272963877841691565153343518072975072325272483790107660074879304460049856,2387030109404047964573515193804,224884997052241263862783437,8430694487672356389151411541123704454840655311,3451281297096645438340944903294617521187448180547081854225625492921813,3451289535869273408435212621526242364463695711778570652692452354203094,340178578526105743992393417079611749793242794773017785558369648069839804079587,1377586654348083477121715650768057411608042,158176825283523236143401013688971399853447627809978515453261579212299953927115165551775707619958194925874815152205593566397087287657242729983]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1859701203987069686898030882740935686248217222159043098642691400649847931934915603117817741300582747449422682176753878843608963482237733069977797916408035794754357562442166267453321575221386112125218013655807372068170240906731222987806365955678486363681829045680993675666922382459196604948590624144124106264120813824826148574802092763505031244675540641409805429347475884935789049827884431702587136913394514658359904438567884881145491429422407220270324490214502924718613417494827695527985859395649764319145511045882445509965522578053140281683967489046158752864843372349233465430064854601887803726984520700162535856721885566461613818960289566229131178306636511291042224555560260972334571157721721534890061692319118065594065118873141362659968766100384368184711913893102553276255276057767231856146705308642809077580046673648703480216517823403729931003842823852066576568493377745663045127077761546665127090544962083974289668084312728103091225820613462568265471277799214080304373883059409249385828853768678708380989092876796160874853054565144734331174330255300890617144205581173555228873072789268044348352114656554539904477683417900497002334762805577406255751498158650499651232618745141343720363490524561829606214933345094751116008997568680504191704842301333539442719687953712234059068282858048235215724265537511059508559788697443212423089533080533147573245117224487957557475485305367008858872933335892825297651450344748205395731135990242239919655224060189348620323597956421911436905712246831120911982559523096144343852433405996543776835011485882635822505046168260380052462761046512585027976854024321780225747640669272935144952658315711983022859026516342138271855522458956695303762629207114594224050105555126766258279833362223699088497744221312423675169744870986498135170085076424488937977659575637838142654583406804293076273061987546511325610097582812518925684365555025081854355250394283453112924573485283157591303189239845120142955612287459920388764150637955998990953613341760753045176649029113667035560081207751463918724957137407127973259548064742611560336594500222720755283742324362883742885822579619374678734393078061958705975808229068127372565756670408078190485411703403841904216278372353408049352495842979062622407733189616052472513612242553312442173037763068276947116546049594834670257768358195677078002796424993013736349119420164320877314246691408564593639629847861737097702160343068147088570557701713649508703123431062553612220183901223920409624746985441120914206164459175101416648366175237270046460924931109419462337340752761208606805657694294523528155253123248844371965734823685869575312552531169184855602856502814772682357452911694607306758411517153391599141438040976342505653726250941099015377703578434944866950879416157486578476530784205092190737823649737376404429161622719949188488451580573744012552159436130554476238235515887570463058223812748203372017604756945943589057776782053309634668012500084443925202505868288973656281498139108897447017977056705118961303054582717)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3451289535868071922950611444856846867592463182788973086069307548278430,93547479546855573033400578130228191609528267644579,37635411622863194136230,123626479781961023323524036336449756855,11151712104870540692481951467333570424154693312,2278081712621916199678906277574,19148892559436278196886993324809937,278086146560290305817255634,20528284579370858365524945493892825,168165922333020803450298485709385572063,162184477570773288781391493674276036321,19148862829527799074759333394587369,10973213573182724382674960595439295627838430964,25962128094038380723412692422663925,257528651594060106007650069,1393966072005861603024132571674604741926679,162184964358512133324504899065061646104,19148862829530012990332546626428700,2525699944805182400079638372125,20771713137711483451103717107769119,299847992139132936864177952,20771524945434970195878797012442914,20771544757314844211622621772324643,308311358410192070333243172,281713809678963120021511973,305893211514971241574113062,224886326190820803376652071,288967954117817928611864360,281713514026654782403190569,288968249265727506011201323,288968249680078462938586924,224886326082681635761626925,20284766925617835183623537956822830,2525681811507571393672951701296,20771713137705137104585426915368753,162184964348556620787362359682833129266,51427804813938046750243240525386918740979439503844303055888179,15091925308175758428873304135507765,305893211316812857969811254,20528066698292148534763902006533943,766340586670920098027951309818342691405661037802626872,93546141333346325454062881673898363198243514163001,20771693296818570590438680422063930,8296879126780411484669234009672628194688966459,123633052124577021975041721492536368956,28272963877841690363667858916896305685471223206922817159536834722912968509,164844069446611613178221938290722381630,28272842531750402201811411519778340621468074588929060040252293440060858175,162184964348595311136352829652300799808,281711300147112576219422531,10883776458845948558705182557170368461099835204,1393965405687982804006898834607387713544005,766340952046351211484106659339263207385730046567980870,18824344281917986249016218195140426,20771693327044077426245819806064460,281713514260841963026456398,1393964742534457083734110066581329967652689,285340734711847585269063543,18824344281914001662184721965981593,11151712112845908795969853706117018616594243483,305894244352561382026780572,50222846515959170317752840143897405220975014971517664965238685,19148862833158561516762497994792863,6277865080623426484385519424314102406412617467449224109985,1393964742534377838641763864785923691945891,6277865080623426484385519424314102406412617467449224109989,299841053911343679582052262,231611567799206110705079548510565811798248743996791376802242429817988091650000,170161711556881717356418629642034683864,51428270740467109760086175125765978958454247268516138853507036,1897367392379986815127811367942843861716919960195649137077944170567356815967690727,340178577501627757984388940625463315863370827286893248489799038830393436708844,1157163764789026865378447040655504972720398459779245853585552774869076954141069663434475216895]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4431481793201851618925170551113860461935437562075001153003315945245998793275041667933997058679445583889553842285038247805599704666886955424337162118904903669760355606213405651011757195025762378478138705301974032484566833654814727061238125400217542834966787226655965849637200788732657224498052545540721927405455530698438432699603950547991010413005789751888725491999699989959637046684357902884461460638412056007807041173349019942851987223479662200845220017130596841264771366418489900475449567973880931859025853600899659325845960517294412265224893963951527106055568853936384171738693254565996808657484244886090871959611046080528091863531325087276906622864424281136033253774323223948339540967298879599299822881338042341454806212488237499797066548688342391302576774843328708827698139690580303039187595270228077307589604172946676525982224002649981894655715573868431538921848347762380632817780928836469625870908699167222240091961483287073177598484139965131069631148674817140037587833784528802793509370371249004964231107019421994186514259528930920989198112960498675918952496714528333792673922987086072065901532552550381293793917449662117281409625402666236242499081235409252384672625307054742784571431366542008516453381384663745682710490680021768491999628321213287356018041315591679287403525790887383117438519271809329108450999362132630311142593265611508488579305803980849791532465068731741788251807851476878516104085815335689288996124539098852465424005610133182816817356531768303357361564273720762918772556382371754316290236707144242312797605128789068736279631184203561991957465931340101663206051989439319808003033345344413317474646956270572427862538784520830838731450705331744784552827097640386791925142419294893660679022064010574470835961734660873464072198819100007407198367271557553468543283495716006087168577584224060740135391189430639211219488245932093956928060414865104911170049962475370502944552146601531423508602190679533056106056162254201093727478202097019780900553239981318071585263205496938536200215319030543543133153412154608721306012736926226497197819952986815995021753103512577414141810939791895286477868349447540944244812806554293548805103279150103171096928092876215537128417016639111873454555614739053034294765810762681963168547023736467119479554676590317011892794470892795827926695326249746551312704229131854838605116433632552877852972391644347287038997379980478158088228507038497217851119405693496581189813980704839994524805731989691797444702822699572018132155425654656471340550972932256854573109869183626217484649158892524631008432521756056291146902874084894944584269024819023680790816358540676681279964907407870710949733613349268301485276373450608522818790589012687667728850235209145255085637425580104343541904083453685386138556290068842111948813984415784819932437589920375752198636911852788139144427542634962815371768467857115105974716249176892635444912720337129374166706524971736636695805497248269511128037129144414942566433376695122920532617157687569331937540661100382557489767872946001460109387485713676553621618704634551543987435091661505799668915972974844052497279271345371061355089932405643865048108306096079571944952652376082639599275477051657816)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [123633052124568553295459630853862006849,170161874024127635695145616275819799017,51428221700622955700199492523725140218538201021982945275978218,556771110590392665729739311400730848624518346260259326,766340952046334875936571261647750646107413031218389503]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9684854095597959642889943908819584815200704625189091287642181952776769326942973162721654518903047143559851539894457819490788965563579076565973070742257675394800823701139454306304085445405345951996298267696677143148150038360256508185756226159822143363854408801101925751610060988399216767912197743080167500821504966508349510269730258242729709356177556468889144775245753573383123647985938034250179653373415445312201646195105962798146646182491607256800436200360463893592932652993950402892452634512570748745738260177841400525460563211625849894106101019017560233384754412221369452587415590819435574653055019157943159366436019188600192154519606135973238958151645346209056992071823798374338087615944393739608176886485308039942360900231069992166668607039224464883058039316230527198588654196670706360190332500755844515998455042736846774841694696405501138209802681743087975856517263684884720058215522047838084377866730830385837399651143112486772963984321999930485045136721180340895427642370364021219873222078505948731397785332813070450887837157065188984382418634396877086948952312970448551651297974526241647441564103170175795601140650488429654556648662038402382940115882089376989218242209150955674241727868216099256127656711525128762501861382588388468672000852350157132371304796371132146708729095870665969048621845648508367721845868975761687408586251359722331032546133530476623368490158334354752071518841591176442727009733046226632007679204901781632285135821627295448725986994288772916650475728894117353130234935662633382273266096114502402749418941446343005790856061285687615448666064848803246986745913219387535652556360329251698688199476024852230874914574001324533184467128937044630615788242047387005995744151758462804559200489584203021056543558306636695966182510688857373359766371899340404770473765623777789455957248312945780070733627870690539123576945266940399303296353029265065673266822951390218687929186438308820330395276802073668335317229249386057147034873245887655039906724745255141951109730440651540117950535539363134818405017032034604896624743031106594522520654375220546335229108997734284521942641850199754080899816943358464535630865601467475780165814660062303287590888331855500107768289006506083629887365910555539495321295475288506225547045183888658656970884166385148372642610564738481160887314382428704868825466678792168365880780961720014835589863702460247626375951863825143243748922903792093489764796006524205684976945970952266767488933196754979970799813071920466334959636566672565139680576661955969232195477242360951055184366708150338230273127946088111233230707595676315758788572736298157961251347872837350877822112722804405245599234715757840738441294834430032722700522383347511807207942600300678374333907675933426700904782278795666364400421364)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [766338392098974238906482223209639578974108053771559750,166173459632335415518588291821812392776,297422760919493896913396554,26043812393671330495384355800753009,1393964742047530683515466000523509624546180,231612120087254451519500283491440936034679237781322583547031329557003050460085,137391368848341310771705164351222258799797501436858,6277862087468073230696342943137744429239433384330649183199,421298987369239192114904634464531237753488705147182144215973798892,3087224931115879182219393953387123995478975121327663152666378518307839]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12740608207885134838649256868341344595573903255252963885957101694462304591546738407852707550716066171111157599346737424958782982160214328264025261429588814924698722903988107269814226209715816091641525276836793659789001657372684956798472303915493713275072268318978712421764032157289074427602678686849638117629336403232568388994685863966055642696860351283039056009464800411060743624455869398850674354713352664054497211268313792210094321186595449904216877256417399795331517603150091619121954038776870286723643156189670086232650180023434243288500540064355948561219591893264089101864120401305331467769501212113443528638319423674353265326062480233098766466523208567198665824197655739707334481728264747489996013942170533451302587004539254227960676466245170615155834504394479992465122402475770091407067507473686780773773821613223915043505690678865888394953629471167135711018978630116498386935265489522571027513300050245449872324883824097231342041070442752008912745293958220551623133372193796791624797887447591195337331206216274911258025271664609124284864544130288559792558618501991575671643731418065481319270732395648982984873791124883428828706018337721449025285606114530061025559285440649172175468099723322729305538043760779544145432525399601313845991225727902325184651712782791118384494103533818291112065381276668433807680539129976276510138676991825632991419821150326361642157264312530655920387089879546212472568321796481288563260204359402718821656389548061538657692446784585625234395784858265786369329482513914625768119131712396634558212581065589021677047692925862211120632948765530583158036147581707667619758418257449073389911195798330070801799013517824337997474501437072408582327860614622250018755088432300870886844256884686434484874685678946157649623807609002391627998606013101732537976890758897825308888860907008864991480448547762589404442320477233637303774083113176243381694264030192609842175462321245694476679325013380386517709780379797934748603903435382000408562561475852671039587631278462953146048982427672801669190429579893755261277327413037087241442695982422450750378528666447686763071758800503092258605165316727138054485056435741534477093182868793335182732590265164637698779072662939303505681650186293826117678130325588305579482132365625622456948620044592391282226238996246485859459802307913115362513839504084998893275890181929814462266153687947820799559320991646508998599367417523307432158547456969820578380258419463335717165068182757166067597956222292145551307285560947797740727541768453730346161182500337758461471923514204318597498320932372929374405391175115835925343975713406983051800840670289269811672775533470703955195685910796015960860565187072953115517143694249357302240745218623954962554221256824936447178193043761475028986820176159107388058869482563760655807197130804272)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93547167004269316272763943255959354532037422654891]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 428 s10 9216 (Replay.Compact.unpack 428 9216 3464005271998287527976367383959934453694688681958031131331195413672065204431274134237311128954463007465326251422961401415741946700559137159661831878782681211753844529286839435392587776534479164131857559214367721014064214857016995619251156925259340881925858294992638411686815060720335799717961759130854239375141395582296939489190450761405823903214688970861542575192930158442738834979031553507015828563570052037823463708004109960635965688841487989257462677922785930882475333475818923916923011957629679279336121225234376395863426509063597220262380525659583922064225497550122633027024763474717351701310340413405457465848210886467667867193148368356886886179603957391116569690901700132447092294715914954399195915145427196393267493525700899068113873687110568247752309301798478093701430637887268955223720149354214028319393063112298133767486293561530824730516125838709416294306465045000741206012136620954313342473257338000028206835439343104355708420006073806367510104743650510585744739620307605866354574081551281481823925390157377257458814295582011581599848090899221066635793279815909873509375193121072279656298761707586223050078827610871109600325878364252373925372546765386972359644114838390105584828430694941223070960012444981907763305594252894341637930875933186922368635803397366240257923210826628688315704656687141702380628343513790856407467683947052456447832055085066007319089299671054869246566750160393959450299942374090245847578645326433571235947419138371003073050027304662428888719461366650999429314226482468566850470668795325095885480189688587263033782117034067874046475769434986260938447071582665835464631032380865069883209212933477800526064912338125146509662689773219597607508439825274899201634590162239747811523290311402909158558427900249201402962387681269914740729757916040633920087249945914677630918292790537086983520149715951942157670606699126988506744071367977156919850641995581070660546330376280358245941120450038878803924896547792539342502187159835725481720120976425419656285079928120458238171794492787673719027299119721237670937662585642049908279264148079874415918779604932624193408438556852276753684289881507279199454063471276209720646815604439335153021297812605413404644933995326330227763238934188305133643780983003222006572633855554843217041629044969989652612684)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461819116388300221798702772066062691899774154368233299901415424 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 9643
  rw [show get s11 9643 = 116244402085899461819116388300221798702772066062691899774154368233299901415424 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461819116388300221798702772066062691899774154368233299901415424 : Nat).testBit i → i=29 ∨ i=45 ∨ i=52 ∨ i=58 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461819116388300221798702772066062691899774154368233299901415424 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461819116388300221798702772066062691899774154368233299901415424 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461819116388300221798702772066062691899774154368233299901415424 : Nat).testBit i.val → i.val=29 ∨ i.val=45 ∨ i.val=52 ∨ i.val=58 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
