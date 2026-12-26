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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760605864921497911300) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740957921293) (leaf 24740957888517))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 6346382602072256233604))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 114908697059465) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 46730922074131)) (.fork (leaf 46731190509587) (leaf 15944596496389))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 46731190509573)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 30238247673875))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 31338296188951)))) (.fork (.fork (.fork (leaf 48932092846103) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 88520954912905)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (leaf 120407194820755))) (.fork (.fork (leaf 8043618171440365453450) (leaf 15944730714125)) (.fork (leaf 51129237069845) (leaf 85835946946058649289785356))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))) (.fork (.fork (.fork (leaf 105014166282391) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 35736342732825)))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865))))) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 8265006124671624773776))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 87650737709102135901454371)))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 1351717) (leaf 24741763391523))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528088969251) (leaf 55528357404707)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 99517145063587) (leaf 125906229436579)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 1368103))))) (.fork (.fork (.fork (.fork (leaf 56627600613411) (leaf 56628003282983)) (.fork (leaf 88859811120685952352403462) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467)))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 57728185999399))) (.fork (.fork (leaf 26940786647049) (leaf 31338833158153)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 97318121808009)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (leaf 58826892337187))))) (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 96218878664867))) (.fork (.fork (leaf 129204361732267) (leaf 129204361715875)) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926403964941) (leaf 59926403915789))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915728511141) (leaf 130304812916909))) (.fork (.fork (leaf 130304812884133) (leaf 130304812884109)) (.fork (leaf 8707655931444491223180) (leaf 1433647)))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 97318524510375) (leaf 131403519221931)) (.fork (leaf 105015240155303) (leaf 131404458746023))))) (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416622121) (leaf 62126769446959))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 35737416572945) (leaf 62126769446953))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526737)) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (.fork (leaf 132503030849681) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030800529))) (.fork (.fork (leaf 8855301943827497320616) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (leaf 63225878437923))))) (.fork (.fork (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 103916265447589) (leaf 103915996881045)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 1499191)) (.fork (leaf 101717107859607) (leaf 100617327796375))) (.fork (.fork (leaf 135802505322663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 35737953443865) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 94902964506261946789871642))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 1548349) (leaf 35738222026797)) (.fork (leaf 35738222026781) (leaf 68723839311931)))) (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 139100905971885) (leaf 7084401006900703232156))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298023808194401632412) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 9371810785588751483038))))) (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729259987013))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 119311039013063) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 121509793849541))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 53331750395977) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 63227757764691) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 63228026183699)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510599237843) (leaf 119311307530389)) (.fork (leaf 117112149942421) (leaf 119311307415701)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 119311441748167))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 48934106603545) (leaf 53332287348761)))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 53332287234073) (leaf 136903762043093))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 1794139)))) (.fork (.fork (.fork (leaf 52233044189259) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 120410684874907))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 53332555816989) (leaf 51133398294557)) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (leaf 139103322218701))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658223678075989245982)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 8265145767599913156766))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (leaf 9445746397716005191888)))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425509))) (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 61029942616135) (leaf 61029808136231)) (.fork (leaf 128108608643271) (leaf 131407277777095)))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 62129454243881) (leaf 62129454227529))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 136904835670185) (leaf 8855486620552901755048))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218)))) (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 139104127639781)))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 139104127590605)) (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324327)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090799) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014928)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))))) (.fork (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727329415269) (leaf 68727329415253))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204444672243) (leaf 136905775538407))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 136905641238713)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068443) (leaf 68727732068411))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 139104127525053) (leaf 9445872513900345131228))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841377))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926084087873)))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178761))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3457297) (leaf 3358995)))) (.fork (.fork (.fork (leaf 3424531) (leaf 3424537)) (.fork (leaf 3375389) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3522851))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3326247) (leaf 3408169)))) (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3359023))))) (.fork (.fork (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227973) (leaf 3260741)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3178833) (leaf 3244369)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359067) (leaf 3539291))))) (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3408225)) (.fork (leaf 3473761) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3539301) (leaf 3457387)) (.fork (leaf 3539307) (leaf 3211631))) (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3449251))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9664782352) (leaf 10200743943)))) (.fork (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080701492) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 1695755) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 13892714512) (leaf 123154966773776))))) (.fork (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 92369580261406))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166)))) (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536))))) (.fork (.fork (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 98967723868206) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.upC 19 0 [17, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [44, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 63] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 8 2 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 16 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 3 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151736094461965,81369497767950,310099059052559,362875617185808,327692318838801,362876690927634,362878838411283,433247582588948,433251877556245,59379265671192,332092513292313,340888606314522,464033908625435,340889143185436,464034445496349,85771840229406,94567933251615,367281180872736,376077273894945,499222576205858,376077810765859,393671070552100,499224186818597,19596021798,23354118183,27649085480,55572729898,57720213547,62015180844,53959954477,57720410158,62015377455,62015639600,57718050865,62013018162,178140481753140,230917039886389,477242008440886,512426380529719,477244156055608,459649820430393,512430675628090,477242006474811,512426378563644,398961164933269543421546558,55572860991,58794086464,63089053761,55033827394,58794152003,63089119300,63089512517,63086891078,34536232497912903700552,178141555494985,204530908565578,239715280654411,178141553659980,169343313154125,239718501879886,204529832726607,486039175204944,521223545458769,21745864787,25503961173,29798928471,21206896729,56109797467,59867893853,64162861151,55570829409,32174977212080062009442,208931102888035,477245766996068,490440443531365,543217001664614,477245765029991,472846644777064,208932176760937,208931637792874,490441517404267,486042931925100,490440980271213,490440978436206,481642737930351,552013629591664,34536448719079703908465,244119770468466,244119231500403,512434434576500,525629111111797,512434432610422,525628574109815,543222907768952,244120844341369,525630184984698,521231601340539,525629647851644,525629646016637,552017925083262,31947657343,33021399168,31410196609,31409672322,31408623747,33021464708,31947067525,31945494662,33020809351,33020285064,33019236489,26577834122,26576785547,22281818252,66311590029,67385331854,65774129295,65773605008,65772556433,67385397394,66311000211,66310475924,66309427349,67384742038,67384217751,67383169176,60941766809,60940718234,56645750939,302267762492004626020765852,274909317206173,274909316681886,257312835670175,556419732115616,547622564827297,547622564303010,547622563254435,556418657849508,556418657325221,556418656276646,538822176313511,538822175264936,538817880297641,279307900653738,279307900129451,560817778692268,547623101763757,547623101239470,547623100190895,560817239724208,543220758712497,543216463745202,279309511921843,274910927491252,274910926442677,279308974526646,279308974002359,279308972953784,270508584964281,270504289996986,560818852565179,556420268658876,556420268134589,560818314645694,379611858025047785011482816,25962752060549764298613802255945922,25962752060549764190503218990452932,35421892403824187412679,295012731564574974149791945,25962752021863252519119547878772939,3367337155829698736959615799500,311907879299243541086212302,23909610725211147210959,2416152785,4026765523,6174249172,10469216469,36780085463,38390698201,40538181851,44833149149,3490025695,4026896609,7248122083,11543089381,37853958375,38390829289,41612054763,45907022061,129756063437038,129756062912751,402469848453360,398071264547057,398071264022770,402469311058163,402469310533876,391706724319651455163306229,31289353326164871090422,394124871286943072905269496,33945864629959086248185,191337842970874,200133935993083,186939257491708,200133397025021,472847183614206,481643276636415,468448598135040,481643813507329,472846644646146,226526510551299,235322603573508,222127925072133,508035851194630,516831944216839,503637265715464,25962752060549764262585005237047562,110874169611,86178107660,26714110299565811962126,379619974628471217820340496,257527913381994995692802322,276870726549865660946780436,302263925118842116449866006,19797899952565706490440786109403417,111947911451,110876397853,20203726429766389912307142815322403,295012141304800008190693668,114094936357,29856974723800339790458176694391078,3783414369405650210799482769703,2476177510334555939557612818728,494455678061052546466844970,23041778044314926414897535674814764,158197117715687752731464747466059223343,2060145022143449308805405741360,2139382855178826834701491671345,116241895730,116243075383,301056917940763964056211769,5709682305685905030576451060872606052309700922,36750364204313750999356,295010370147117758516138302,33650536567599694778687,31288614639056880046401,2436495720376259463441191375170,309521760167592166357209411,28042366043830084112709,301057360662582140735721802,30550979072081988686157,309521760131563357258617166,102284431695,3773395991840173693419877044560,30551231273664879989075,110337495380,3119763651097492908273139454293,696979375635865440794415236090395668844886,478750269027835068952154455,102285480281,301058098658518453699350875,295004909280271238586569054,301050571450086497807700319,2525627403204806843238224007521,113022505314,2535609513438380717716632736099,37783417958417406103909,309521760131528172886528358,2535602258997640921872994177383,470287788290532664729211243,105505984876,20771653705709708188292620749050223,470277161668759962972721520,67797605706495997883648211980384342388,301058836672367999631790453,309522645683378482124132726,301055294375075096216506745,664302963572076130396118206641637491347837,2535602259293131225968621687167,2416744297419774144189433155968,309522645683402684265075073,20771653687573164220604610439745923,1881890119114936044387171766660,24015492190628864552925920927945093,27009186215327559356806,309521760077451992008266121,170161387157184808187556202357419348366,111948763535,301056475002715806500065681,20771653702081897369456455469699482,37783526058004213338524,111950074270,309522645737421677652578719,2535602259293131203978389131680,284130628156466261864092065,114095002018,2357267556681259363553881133475,1881880445346907620353327534500,309522645665377284733538725,2515715411848028972333639930281,2466266734841771506305476989357,34536232493505190302127,297430878405763610013012400,3169281252668854067275066937777,2436495720376259463441191571892,2466273982050450724810612576693,308303240906033336071000502,37634654943360616010168,114094805433,309522645683349892941975994,309521760131528172617109948,696981374102783336584288512231770889916862,37192671561568915329472,301056916553430933890142658,302266581756288516842918339,37488324078818037895624,37487819638276377055690,25962752060549764298607202233389516,25475914766626949163754738743677390,23041728504950476403144989771960784,29856974740725743986936139547644369,696982703330798953933988280747377105998294,30830530399284500837764638853992920,3109780340941191454815375233497,208705590738214787542045619528221495771,37783526084399740719580,20203696709534483516373652621890014,16877015031739133515244394089550303,99062551008,2050233034920795848607724900834,301058836456188620449812964,250274653576205597506572775,3773395991840173693417729036776,313127431740630872017408491,70456386216624323759461067773664432620,23041728506159402222755218484400621,309521760131547963826409966,111946928623,3179141250915274771734955692529,2535602259293131199580342620658,2050258427971232285393815507449,115170382330,20771653682736427095553918586753534,309522645683378490714067455]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 860878261809359968779970706864531721354234192451757227885044569742302013431020500743561184884694176714975870043120404150524478111080600697766332734234254541266432958492179549807128606570447594829915240686320808639901027744560433115843088935378178184025261340411724918758716965773136774790852013957759657578994640304414644227666626360936120430703088333177473572608659938232177360151403242908388354136038992736522579469713557446800438535783584650358531438163028879097059036543659909991444026655912479685716326948729624400850047767137815839804227314728310671621329190710204923021553248686556889118298107065114000060919728920056155562806424852752380158315746243183311638935841566459644320453456987006993932139109050035596327785480931513032149707127920050449243673025522071804351549260983533899960254725078927061929485866434412345813376398974773879729547095769995961921806776878927945855553965383975821875956600254455903619591052488502584281594873010598973768907657548450186386049306169075310304381302275033093611679283396930160282603709122171239775521429830131076436480856845158490178553902974681961869063486474131662595586555080060695382313043889398158444609254298922682789619608450117156687818344028307161395293241224188594892215199970592188256471089305710072741800627551662939948549069650403207303602798939401497668392779574905105604154775611903403752448208681516967511871446301661416977043891970464555648081033619627018350611998822239023521222673676342363292110147534945278191801305965685333016643940128709956602792636761898040551049067407599158825707943132305775993598477337053951205757030000674467407460449021116997214853380678977561240451968741478031289288634049551362821501728163649272712030311119000544430285468851793502358476897048307391520987585925092240950822443008771200359992245112648056264259525470148376128859632061779648200349022010276854617261893127748143480844443155235759448675094139962001845999422900882187185408162226831378568368885430090331246490069641714085277231819488296377789121515901263118442960971425536504222685308674575722601558405645102474862240065433492901844439908009129443705661342012356583715441656457260539093573332065126929375786984075697773568497055188294744383390436237799342841141366562351711257733067351248303743708315202735575420780453979179631914446697013030561800329587804284288107072568793519656355242850034101868894533421883499506472409858383215032325353511481803950924315661504249388987570317787015800483130702091935354454702476775089836442778321156506899723406928805979403914653360148269339947917560754265186345908025100158727099124973796388575328725720183544991848176062803974760692026215416511101583400998069054459013538151788810352727777879789921577026370813549838018423102757533255466007385128234824827179175023825307294012352516290581648567399110064796159092737796038661740785313307727716486169114352340154175603768978541442507516403576608858230307913639349571649842708673201512741992732180967309808348925322548201858609127076034703870747381866679000742401876854764761435151427843382231023649958277897124441862548577274734849289394917342817064624388510814273057056470233693601650794388733955567925376278982491061348402551617729075157695712488434051094153528369298657092959466688272721468737044048919788746176821472327756813444257343334110727145687928470881739315642219508423661129204617591906386283421243614880805930097250912295356706425135917585884855424800779434883968224001623550988265950976554786010975013360519563413342153201048355797037540053899732576291239094397645888277685516790845110361769161454579601126246133518600622319382895990852953754660784164197814690202770380039918549030555326769416483170616427452575851189969527141771215217919060972385337866013578900368018200016581737325715081065080884625199098909811532225484937384674940901143822834511936860491392741840996670382975569551193204241595328367542015375422830086775288681239748804769751612934673754298303941351734931218349337915372143785907684025693803638591708239564576949524472395148642056460913380338219646238973220267900195863406849094542191307580476695601283566326578087836791303273986110001625307018403915867524519449074824755302151526532381546859415489082148835050637485087916531165005623928337966297716171206759356703260265669488688008402177097730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25963356212772719576015554511016451,37783526090996810486276,2436495720376259463445487063557,461828554846790351815905799,37783526090985535410700,37635916008439206875664,30830520495764186554687255288386066,250273620774712451441103386,116242420251,479948568225676996370371101,479958604479581744309408291,70457359891139638563532955323616924198,250275687007998150288773671,110873776680,86177714729,2535607095438771179502602064426,23041411575373539355751948296426030,4612246824929923632,2535602258554594543211052962354,309522350517465511801360947,696982703006230821012279327862065770959412,2535602258555153304059267813941,25475914766627096899847914417197628,308312981777792938081489469,301058836672297609680687678,114097164863,115168154176,3119720129029576518541408604738,696981374102783355927101626065835537732163,2436488466673677722497690833476,272038859977999495234589255,2535602259293131190784249074248,195868859424670205243167305,25475914766626949163759140548285004,2179035628556287330485604749912,250275687062285475521106524,30830530399284500837764638585557597,3763492480676610742045980365406,309522350517430323134304865,115169989220,23041728506161468258095874416710245,3367345621852282965716307153510,25962752021863695313052498836361831,16795568475838766425506169052107372,250273620720460315686310514,250274653576205597502345847,102821302905,696979375635865440794415236090395400508027,3783299521305122770042350047893,2080014525801965732134944946546010033033878,3763492480381408725488492254013,3109780340941191465814249509721,3763492480381300654490599134042,3763492480381300654491941311323,25962752096817538850997489246409568,111947453289,3179160593728676871368181158763,309521760167611944681116525,6277856101523411171342219326944996558176180666646217528184,113021064106,86177518507,51428197183679784315635460726333283026174189212022241019990965,3763492480381408776077034001365,421299791328704793113685694270122253916587613281673424542574220273,165505681192263969169430495591830688758,37782660986402049463291,36749337333016075899902,3109852885197285618142229107711]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2169790783421637293252143230348679703811058597460305576210277986469852680857614984806028113470081617957364170888646546046333699090212387645603083553833573924907005544949360985283566657590627120512376543592730053856753927652609720534161777478965018359546266566034848507135113764538704685621110042461457234171260192938128782097042002795729253866783850601926410053829292068582212178826053863099282406283950296174917420588562255225869867611277421562174319267684921600954766374929430428996203543603469127684233602532123091557607588152630967424668246760927690284425681406288900381744812741478165141817091549660914294499625570683626984636220490098008746612877330896591650307848366384837774936692562997206530133618130594093367747555097798456924561197385423779510497283976290238812150249790311389980400873931209802993290897152698157153944412261757886513355431318671273149539214155649040502429719318059289943762392555756050897329327919215712826867613393799752961734021403798170762997996385476906993194640925727881020152783748112694081838542198247986868273643031668011161588310562732085247162207567390291170132200723208894620747715008733472089803112637925905360924330564495773383278988001525275585097059123866383853459392698685318331395786444283622874794012601312665691867966491760626198428827442915538495268314872947644210675108608536922669794339256791455366228153259384039192782711756789450311981108970141888142551321296161044155390310736301869469132309320810552503153548983711649113447531138779310247348262513797169014306248181713372222087934092256052534175977941043404057195102964809425613896562904644299948130248696425841261649432954247245395735317019230625007549633674241350845291588892801800097178854540790770803786034220595464468212524416222314215675946590216039335633089283948409504812906461560336369678798764504297291609287425219424440844880581304134012752430727433559992715076290785478740636118243390366878991881083152157924704573732779574511096544096637274567948284666145199329895188646793720790415854508904744154138937613453305728920204343677443052213248970001547185287783882675358976326682664937891699500561038545805941501469639525512792831785644039641950862732377534629590058207862814851271204437470356491748292965113428761956335248009225808585730777860625284653508013429422606132990853671650020630039956141778907725571378321705589478336851308441667005024562817283621672018083321524500713815359095158117129660756795789066094075826807175927813745488486537636959146485325080864682081707053305089583352042934463796746673060676072959120582262535787199069682110623251254732480015436980673519703016560790124552072761007752102381298511464474695786100581384575341051255331086471371919340701055052163310743272559020515897780616034757868793350842114320141533454928229661737155403081664302897137029439458358453104648444659467544896750173697715176856154787578090010706784705006716676301246090100459448837652578035072034869133599883321967945006522990725112733712344698930078999921425130557696977376809124938515934973733132362242499552008419176499356972593290734405247602612224596132212)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [165505681122933281897629269282576962624,165505681192263969167737124535458010272,6277856101523411171342219326944980828711187889020294042785,6277847106710915179608705625985757737784951589064038847651,51428123498175817151354516486695856197866849097978740367856806,114094019751,309522350517430315079472296,113020540073,6277865080989470932409748770384593037554060655069838087338,110873253035,86177191084,305888783467465124878324912,51428270743465745878300661926990774440541971418896878216844466,109799773363,2080014525801965717620751525415156205393077,2535602258997712979467032630454,461828554846790343225611447,2416716485041508486718147040441,208705591065177247087144449388737107134,1822468994867658184605565195466,29856974723799011120428926998320477,24583548243775866126092999677252967,139579116047406914187358916927346906491881717667177,309521760077465184000841108,51428123498175817151354516487831938472690503372525242134992282,696967412583903376551116235834102146799004,3451282952444139657310196467011345040897315756541427174825750298531286,51428123498175817151354516486695856139837524186644815973094873,15543196587818642464516651336590273787188150948880011786436349695294036967960636593639,421299187697056294103896199059012453497548998874990222580997068269,70000334499587727523079198975775422830036895389082760314126829141171437641515917334197859788576560639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6706852926580860310815489729276451548011134659160825289470674222669461478887743671436256422373507372386314926230637724084559015026997944897380884860979786491015055313662141331596906001961311091266921552686952888740987747117913577380416398127189743741788235277437396306335550136290569197829619227829675648841054190046505486304717913989491613846986016070059693960139666407326460011272094160090451078565984696197878602446270408720293748633848917359305029499219521305983173829283899644728558516410364072263969065488808978617348080979989532944470318448750437170841899695404689938456038651434897902189128647401587268111008818602256502816639844305806850152008761532066104571124703500404026961287654215960532689885142663532452404974872684640368918621867273746300898343942077549472329274012389405765177663130543167421946188969203758051900427736034637557189596764864946933394254580852534153979728902781539500224662010306582412619814258726456197797114448630882999809156144491934396032244133000013829736775610505152016148924430098234899302430353106878186495707217636965335922125606240876839122338197778969988298280611899603282041598037615237652012728774103644844029197039641972098305139661925181212833785568424533859290493178359399113763240028935013632857706709788441811892050819564877297937922427194823388916989773980856198780026552631856045115232854713442714096121578905378693913210126820712848622112937991246575994988008941710354275783389236197586150877323767568912799509764866103882381134146247151867391103920763080026397949372455612444579508073676043302225189633543195122616155722235000696322050495763078190738146789791966406306510520230021552399555509631203757545529451514478341271846707147217604858083409270100584948822249260304274524021013774738269424562756940843081916233017749495788500102063250431070022855352563484169476133974432593025471375036519165842524020216162425513400523519299365750542407840902850059619402239519185341504843000108943202295841962659002238004581565581650779816324273362330458218004186260417856149557980588438061416151521157158200184108306875916939338317665972707325629387085746092148631729469820379878307946398596288461440198666134958082414556358122936526076140682095394670639000659805480953408089106232354554270120901654161216452675499703556186919477524956808408246425548821565795756616883533634218879772240740391160816207322938052417518221721291788060189967560864485010316914502879084284112023770658821191090964285343832475497470270437268210605658991883460558472440344971025107105565798550122503201516423004246898620364466173306638573924159850779604039450206980380404038228784593350111413801166127449583971470966207538982604815416379772945629725331033772702693699512453584376337427474636441920142972591321318630341892852549318366687560521414722234570212356750963189021916624715899158201142925707398950357790064820824552809893205432267980572476901794663930528806)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [421299188530778766761498592164471235786318147883366810120933513012,6032453256304777015249171479592212731305688902617535747894,6277847106710915179608705625817357997890092588914992650059,2436488466673677744486849550158,28272909951358905744648747584221873341968009161988586530095010857662453734,28272909890472224041362371893883455261712932027116915416344299205691348989,165505681122933265662656973984467195903]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 26903143701768267388715449179136911261925634084906306762855104489491184146255437684389167203990141656942074969777976899368944005939743981251017482044325956551477241305742388530157610882801028657613061321913578583817327717942662673966224460205329956344627378168682168767072463525270915354501650905101250596858859827244874534057386865054122903945791382333633815933069402606598121009471624901287136952759518652075067577709748649763482377094360933339710482803522644528616467964080380878467061737316549409752122410727636935816230749878831006586680324276482982837469140392236360355692609491577603524888514027683941225946919242198294248260223421218467251526041188637879360119747463553624760360113832758117338190657429855115083822734959945419243208893859169444602037562151571266487660612047838185799334489450561335440218402206518917167523972210614363594911014056284939388038421447570499796240314808358234916538566075809399186672633911750657101503113441379297673416806194476893710225752050308491307055873721283257677974053938845288388983506576796991951949494199709224190330721330937064288064785206740422383778061726437055915552630625734739052732324373892266812642952525363377079289240780942321330628624475574802990116109420487683645716939181164240225788685797405426900878632484073567403513528886121158206386710792688142020799469380668504945868446534668356598736585713404080367755253801868642267792417382607249300093776961646682970537982525051783999596445466489711352981807358722905604429529797616039236847014253839182519073255592052729651800452254137230385358114064655529194999305568612920358016321204384201277063724414775458247840726209931367334279940032682548881489038954813375564817578588082173564324029873610863999980518233804820292208865938778938181913359563560846429488934655717977181121639033340645960257581319106663789123146673289212709212591133779840969978054033062924125334444818499747319964946457037325055004934728060865390899426744924294034598491151250846226729923707820492691409440050310122356081313320937932765595721780281713812606527978793696003755404610385649973373308849594515330148051600747656345922421014009920349604369085444603224551180194351099522804223303572679112126912907361740671586364254721604798765010453696683702657560503611601809487651854116517982148309488802301003619355860115941238955068877592610642810882843624754902837496428141674834046509250087153961160230368533471538410254627242645607467879282293453342797737824844082721716781698568865500413232070912548236169409106987893864379880248824967944715997685758691936765110885565554183357531692336300116716540931410387610257533441787652727937739051987993520566214303658348611576897048198169248172918779119044453820888563573544461602595748042323663950884607886717)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2466199027616526871086307973167,388084079850297972158830732,34831632655246777522321,111949289618,2416744296976998214634350712979,2228553225847625515833628432535,696973397761173752458366480077895551162524,29856974723800339718409370964760733,379620269776376397172643998,85080896283817780883480220993607145633,5709671402691565407028321741493552573827750053,116241963174,23909826915584906827945,297423793991242611088890026,33649779844097590302894,35420667275173707651248,20284846164662158320711406885869747,23909718829193849739445,3367337156862788469287585192119,34684040540910610684089,231612230528694076864368313064564926968068656861260508558185164577937994717372,33059484033738884520126,23909772878986988361923,32321614270791040506053,3763492480381300700669818607814,696970071039894946381681397786508253993159,2436488466673677744489534003400,37191554706249824999626,3773395996563116707419159271627,3763492480676610709047746140364,32026394321216353147086,37486702611429177891024,470287197922664710911760594,3763492480381246595901639006419,459410703171527897864083669,22717170333583424789525594193959128,26043881718313825678707287722989788,25962752094399687247816819125557470,421299188261089483122634689985164942063890954164825644161846647007,3451291181574673605939720165574383852070996312458372544211092453103841,3451291181574673605939718470701413216045960785197083893601142951549154,3451291181574673605938256969064082313127757100364367610581487019006179,3451291181574649071043826348573902697169590008402691589478782841297124,3451282952244057165222251513743282556533257166885885053573824158537957,51428123617904954418597552092606830294114855866822424502638822,421299188261080506579712024386182163499169000438746587809216108775,3451282949029788709949477636503268199640663688587417019953551099468008,421299188334685194986829225583190251713341799973800464717513136361,3451282950033904230422288033255987205879701433688419344517645659445482,3451282952243909985773336923963646307043733087246427655244994994673899,3451282953047354520898887093303475227759425820642638297563274513651948,421299188530832643557857158569647896285315520172609293787652331757,391706724409732243803740398,421299188261089490795652106779146091100756915609539167740540918000,3763492480381408751883483224306,3644650234838908650420291541236,188758245818256041771140290495912909046,30108185147923100735735,32174472685761461819640,33945143970446965807353,34535655962384952006906,29517817271173190392059,31583672463447323908348,29517817253581004347646,25385530408289024743679,36750112020318482077952,406215605132538870822869249,442485446296811935570008322,442483380261475680100227331,319167042423459685991586052,355439244482743809409620229,423142632894712303955417350,3451282953649882691792182644922239027800839110576815825566237599897864,406213243949297436000262409,297422908529495076428683530,308303240906033340366493963,279289906697023172663089420,297423793973223807016081678,3763491271455481050856539724047,4278468278593876283036271450384,4278468280955347790035913349393,4090253029095270880087980480787,4090301392622498481251604568341,4209143638755366494641562392855,115168221464,113023031577,4169481191609535217681524431131,4288342778194333823703454947613,475112864947218479671548191,475123491568991181428037921,106578549026,106579532067,421299188359172195278043563408725216026648620139337839896960080164,421299188359172195278043563408725216026638948732780922863562430757,421299188359172195278043563408725216026622023771306318055116544294,421299188359172195278043563408725216095974471265138749920485742887,421299188359172195278043563408725216026631695177863235088514193704,421299188359172195278043563408725216026634113029502464346863606057,421299188359172195278043563408725216175202633779403087514029693226,421299188359172195278043563408725216026539815930002691546153195819,3451291181574526423500571664763556336740571134174752579437186308282670,3451282952243934517678996829932936196104238275732984568927419179637041,3451282951038338623717732871444276969690275785620512735309299345791282,30255578934535570725171,34682797512225863113012,4863988760683452727,4863953572553267514,37783417951811477477692,32470161148247404026174,2505885652097600298778958633279,2416677798529620899475105159489,35420883269812655397189,3451282942601202759546986746015255673446206247832958341706792106367305,24795342688717003561294,305893801810869576514279759,291385954105665107338074448,421299188261080506579712024386182163608134320263891573842182576468,3451282946618621438960986584937841385139724915426064660850413692426582,2436534410725430145565474789719,28272909928325458312902160893059030697520612507678090768573907289049569624,34240472021809630517594,308312981777792936201656667,1897362867705671565399960597450614362687149437348379756554265646089872455548541276,270825064199759061132024158,231611678186757110315685620060259148643942495041379740763640912011732508907872,34683139858365310703970,302267467019820483630143844,32174472685761461918053,696973397598874853089400212283006481111399,85080896313483610685307660605618067817,27156778182317086841195,1881891329073773311748234582381,2436525944407211570107343935854,303476393019605481078004079,295012731564508993519982960,2436488466673677744489534298481,696981374102476294813105850433238800832884,85080896313483610685307660605617281399,421299188261113437499979773623460858476740971906816230195257579897,85080896313483610685307660606423374202,411048357058066173695498620,3179147299677398366277094480255,290175256011325970941254017,1897362868810328481028280494552240794926897139919688061889245038203265205064866181,160190797717480926928280161294508759433,696981374102783355927101626065837685741962,443691420259010822885677452,3451282949029788709950573762731266376829316452211954232218293048875405,3763492480381300674281539541392,279289906678997778231400850,3451282949029788718928943696264335729084103300796259892719600643512723,392916535835196397548018068,51428123453277390592500373925518316901917766442946746016242074,3921925832277013384419533461916,36306615475246240864670,27585225980556892053241344731945375,4090308651047897095818109196704,122302606976214152304122268360259017122,3109852882245806566348700850595,3109858921414632362678089488804,357857391305911442713319846,309522645611320897482627496,3451282950837741117332105015977494543090599285638941619180645011855786,37045314008291889781165,2297896001934901052658784934318,15701118585837321164321657661906027670506838448,2337507670653596706381431478706,295010370201160965587343795,37487080986365644446133,231611677971047912673532259261147077874057607850459041821569981300725523585462,36455018197933184129464,51428123617904954418597552092606830294114855866822424502639034,34831632655242214119868,25962752096817538851017280992876990,4129898543899848922490707777983,230931840426270136929819073,28189921929233952086467,2357267556533577324573147830724,4129921513785785709194967849413,914746799889189085788320324952080806713798,696979375635865440794415236090394057906632,23041728512206245164304390127393226,3109856503562993133419739552204,2228552017806835285577062619597,27156489905753658497488,379625582438669625524034001,290166990302589734903618002,168822178809387606603971444087015479764,259947093583189105867266518,29856974740725743986936139279145431,2931723701008756825879322171864,34481304692310739782954165007096282,29856964820279730287453196325001692,301058541308287839143500254,28883300220580402643788181124979167,229723062631075845329590752,28272909954657348149324131011943775837337102147446576025188761937256552935,34093618750726335109609,421299187329248383733763063186547614235068841096383986021109242346,2436487257009826217531498338796,3451282953047575101481548863883976934935110246984873253161165541775855,28272909951364129102459215442126511811067813871290061777224782442339932659,3451282953047182782623087196336237199150874777784696567117741185473012,388084079850297963568536053,309521760167550372834744823,3423140386208717305,309521759915285021760068091,3451282950235041279999834305523391352641650292163377058802472846268924,421299188530856596839076014209764595774730987267496093756406274558,309521759573011450078992895]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9731211549433343385601840843782528131052548113423910266644093289169524097889557169923467287698679255833807820636148426457769663982152000219213908426253713544081764199704123161459016827277265701868223937982164936041347783885695294354379376406615010694019871944438894244219988107373548250207328425516987455120175225135792724380369614209012378312585172718824949752678276094027889553560061422753870581659668462236012284718842603009488261504539533770430863864561643420395109711108343844483929722210942143207170661652428372250862305364530590453184353864026604202442070467507535071661702340153329131342896486266904666321558407644017515200099753321091156192216424663028545819521729638181351309308190907964064962975658190130756067290739402292216177894130279032821695704395955867977283708402480094565165944966911988246364304406376336741908989054278890846909749079230192861340457209133116743020462788275282748372484222071109863685530368151261128217617305158902399371564570176936446046540608204527966154789942999619423397035195989870812564620601542309546185875386404181685476337402728685858616384484840643405968978260717936051415917847474882971977839772438496861972508718780572434527280606397125626983678510641497822816012831616692892856922254999356245365911151728030241932155297958300195791826908628247920104777496071077693222111907477605216740100327576947446747205458702089250709043470752612068515180172002112182934451672176844736968174980949244223773132976423640529709717021542104351308118492184210707485199933702488060456107279200833194825767346855113777398099163285884480677580435930621399979231211844894422958512436924655577132121870210576881527246366022196637534725663564606937241047496643934262114888798588694996333249798213459846505405018742908523910913335469347360415095977366404510690594718742917636513437612560015146547685523190255937600529055198055093810084815290744989771027707039654325053656029078147703601058818449408661554463982421318979236809090944462631909650585646095872598090168299946153988616197736481435013429696799112244254638151110771952819189071389596609861267584194650673012464742464710810732100326861397786877480709705468068562721887823853698942700615577195068991043529603583358715430782002990760733905580494512533910783371840571081350303744771952897230182001553026923324553275239105031830720441141797455917011916021006563065651566440465500240386956382160233372703097427005662216137320089979835485298126420893693417447429197133577825276031715214739333677678198019733250520678971545268564272156015798872295066946305739749110679560840770611114638172600653854118503835515338252446458204377120536784980494423548829167322108403382673922134744694681266066715305607043370377740144651977171820832763057623492855982622939745364488280302440856504676414841645463247162463774312521937964484086372400613872894563788235014523359504008002734357019814586736564914914167569270108117940500869193386061276914691652351357666415648115055229054249571144471665229114443606941008294339234628367149205414617691295276527590860205039259350352470707927402006799846092560861823529634948114619126566856364480023032758909428734425420744298349638689211556871627887804093946142141989447670621491643603091306944360433144368609799682258908910660738180086085901593101601840284311877343749237306990681277263734848326028776188808520876490048402497519070516878078003983600146762514539422531413070252997576647634081530183363646955957588914230491892694270487754355045577808052716482297034942427660523559191675517572394367689128570122555475600919186376941937246981809396941180421248587971880141190949717512518135594664998420180671967527795612401366372259963077055249932538133236844082384790955751214226013502835324923454406787092)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [222466703393909317098969601,3451282950837446812337744733686715630240880439963810220518576636205570,23204334450932379557535878146890244,23909772878988867475974,24339485793635942417321298967960074,24339485792427016597706669793253899,3451282950837446875195103412063000563980239888872739197013835912223244,28272909954657347879610902130253844144620987662066965603539187132638599693,309521760167585557207357966,3451282953649784549220208549664472983778810753730522689786288498711057,2357317124706043034587751717394,85080895838114635599865756829499791892,33059303711606328695318,631635859755516942799583184777927449516571,25962752060549764298615998326020638,4080405121582948001592711846431,4199247365354344507983027771936,3451282942601202759546986210764703136872862754064843434023210930051618,2416735833167915194939288623652,305895130138592277502958117,2535602259293131206177143953958,309521760131583148199025192,231611678348552994231629620959056331221440499308597998065647449240640802429482,225987908175995126700670689653323078188,2476177510334501924960393042477,36306507388855183972911,25962742157029450015565003040397872,23041778062448813709110373809429041,25962128096456822802563099775244852,28558890586300848794977315641629237,231611678186750526288783779911987175109617527389396768934011919449750695221815,579285906007988436431581652728403278976458865303760303301979675201,3451282953449383172332257995429214836210998602629713380716398309710404,3451282953046373615996947731821523667644533952782138665696805826501193,421299188604293654296502403215796066914971641405660862726951311946,28272977366043552165387975660085590047690622407040107420875930948936309325,25962742176372263129407868882033231,2535573241236087292592080788048,28272909954657347756912483638065320374059483979834001537608393509185690195,421299188604392429519419823770847580032869385706128422184403507797,34979170576848733149782,2228552017807249618943145876055,37487819466748268157529,212694653870081251430629978591428778586,37488107906035924114013,421299188334640289618137594118837210642503536965363527831761361504,3451282953649563869862323861668869381806901109208081591352694059997794,301056917976823518943517284,25533266393684369480297,4486124022847380075,85080490189924980418096507144166087276,170161387176995477069626962895728024176,1101609793560812796280038959378483634583517714694806136,309521760131528181208062588,257528356446190115056556669,357850307612056555664677503,37783490022612004641410,3367337155682124784364033809028,24015373314535170207209913720806022,307088411101201899805121229,1897362868810288036171967061973158219415880792821852155005731646287334223068961486,281709381649664939238496976,149555675508627120747522684244203805395,421300193063227830482667594517351264605556311383792749223540071130,217629079942488143663766235,3169263123504034417097611057885,2535602259293131190783443770078,13630789516704225927292148277975777,243021246520722781740604131,4090301392622498481252409875172,34481304688683962324103680413309669,28189921856644709292774,3208861485036234814373688154856,24339961188000683932649102191532780,37634654943364911504109,362693684952237913229597423,35422018535405181606656,3451282950636775716234601783017848213540400073670105178917583360793347,3451282950837765646248263322786422511910346080013516464879287525088009,6277847101230150218811080720097424262748708256227466844938,3927605124642085643,421299188334688189238308707270543921512663379197570433505280563981,3451282942601202759546987058225688453443006081051079884879238590798608,37783417916627104865041,37783417958408547638034,47815762257045511871251,459410703171512495842433812,295004614078322860752018197,459410555597559907776633622,421299188310117367808930118696592926874391449509835091103187901207,259946208121428378947197722,513811036672437910421019419,279289021235282238562310940,421299188530796725693618114300194898784035971950933524697626614561,4209143639198070324804252408610,3525793483957514632296224037667,28272909938199289199453216777634833623582685121806322177719809573269707556,2812711000024906160493820418853,1267792054142494204109090364200,4090256657200985375872209492780,10304553583165017636569135665093421,23041778053986333224013949181926190,20608176124192823071773857920719664,9087618921352024811390322480585521,85080896363065285472934564519535352626,70456386216586847059251190246918003507,696981374102783355927101626057038639700788,1393956763190456577578779753760967287249717,231611678119342428883876668986195903123414836086379764003532517950549805407033,301050571432061096662178626,28272909920091306097672989868802341552570127503327581677144233010378218322,19959772940110882479102898916301669,85075865770822369042751486915555171231,1897362867374670820194219558195895560094295363446690677345757583544462182057778131,82219369806885551952430649490174469519515274648543,1897362866711658328491107393578834182668211757396390339375452722198339885005020155,127329866617886130719074988326792159325099323810849986788372214834188510865608595332832252,15543196604105328320148752662219688593822629071918781630827193014654371482607710641151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1017729069203081918584579170338626522364230849770799152816297585025889317943889541821245312374753388518763477370767353485072879741685876008286172976979894834943798425411174598807293815044463248868557570517112113570285519306857311003671461523004385792975770339643543000738278023301690699305440675906557292840593398118959500141074795956408007839218428005385406399916716374222572683732415816204759972499729770805819630032601012376939939078413352014040963530115394640313613370640537424794251087719223308505474015846065152710118451440525160835376411370991957027948826960496792229356333939833100547803675357890307313425895962993564898341230959630079394208577319949281102317546659366592620404338275333738157077107983527730140844344717072605138409255182117387940241113309301142985705591444766445169894440491851280971861313650537862807191317992037942908153821585635091695050748510007957168563409726302018639789718059621482041893006056516785961596668974729852873515239047455580281057519379362475927313968730366529082940479544398863435815393277873285313047043638775988513326534577862137792703113082582260725651998567617118697782007623867753227004927257588790478229997362716560402237104937304952166905580705248094590424618676248628146752702845070220243113184969553904495597170645018548953063307586757231243090287147721065903093693534231851249249609148445424310273591888677819929574141958837524242622283399598855085226434070091362678166023961718556373014952938889724651373335876785786289764819289178758317578957914024928970267836044227841800474662478487860662629761486432733465748350589816184095290532846775520613445645068501196738100281305237734707011852051154323325653266984218045523515488256563152056783800117235026251003767570068158093469641093354358808257442124363137494390443603079169768979591735232376794106565805420587389022056435583188656827051397760587432276990854678653120949382610160570772684254052113294781362477983686888858252711723866526099156249582437740747980258284008021741833840420533892949506664946283340120645266300111658767057262866455265882277638426067204126226232914994371877475668979458463422194084195929699678309235589518172346255396537152405661988785155004489403765340033168130279870150453503699304806330223005593994760281685886610754431222404060316789129501145316935992628326453321848774227724793144309313877819800947706914575735662175098037305930667290906063295947035730073275166436624196393635826354184950907753516997024828517334902968770581532264212446497736564562531937769249505470071059653509661399893529241031572056101529609579861277543378445299980420177603309612366564396894713928836405246330293064661147074518156857950392190975464343719937842476620540201439182787061132331936199294876160369527720761577045317387665108448164944712825813411753940893556010657365168677735517434911546240040209672655687349215092034874210204408131471760648183890548995689696747211262035365838546751761514024323063681027651841625393109891721816382233713705775604957541320939179684294472926335276390796950666759805093965459570366123737305731967903962461187106106440660331240675714632922392805630858248143924547079593098614065541310794125445855528151327797420310914263946660896381632959909625979307434913847882323777255040077708985679521065793708952500402686196350508115012994741126981236569727877262032317964332461991764944146443011300563010690618492898)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [691534862065506381993547226121776928300253,2080014525801965732132583763304575209905374,461847149182795861154798816,35420775183421598506210,37340497948865331535075,3451282949229895760881845782764310512167088129238512153800650416463077,3451289536070140663967586405974433472050356804504712658594864458276070,309521759915322405422931175,430393531643407235837730025,14929596692195906993152298375093482,34536502762275232357611,1822466577016127052733388954866,421299188334649269084197355186366491822859468333806350999265123571,23041778062448813961316353404706044,2436525943521749829174854393085,276871169560024181851692286,24339485790008722218605243905121535,309522645737445878182714625,28272909938199691007524067486766384315306427715671793542167733136291437826,25962752096817538851017276697386243,163513705120849009428325977458597371140,32322569069099636366597,3179155757435102593695609920775,307100808070002313457343753,270825949751560991858007307,23319422911065019686157,307100806844889060970700046,309522645665377289028508943,2535609513290770771524779253008,2971186667866800910915966475539,3451282953449383172332257995434668659732419142958806345705279179365654,25962128096456822802563097896197409,85080734143406172115689785660422921508,297422760703314519340653862,3451282953046888543479240945675432396521661918421441769206281933856042,2466199027616472814692344634667,461842574390338157274930476,28272909954654937472508595780601486931364702159714346927557448745209470281,28272990846016885152118827956866918632358042439913633340834098649727147442,309522350535486504961482163,1053714924651991962367140609291533174364189976364359099,51428123561032079569681989193854886162051086056535543182695870,279289021235262444668558784,2436547711122496689609221283265,213351478877943934578174558548930469320,3179104981370069146353374010825,28272990841080372240272998465392109524044520964150296565517691138561973712,15543241090886109706248984805088140239934387848193065711303690291294608314704633699799,1393966071762472687780312526587237726494168,309521760077504764539870682,3763492480380958365525756190171,10385237520852339971038999866613213,28272990841080372240272998465392109523379744706981009415702396030411513310,421299188530733868334939738022570777586466295829384227223820475872,28272909951362522041878170541258232012083678288422198889672469525405015521,2535602259293131190792571592162,3451282953047182782623087196330791352052143977453409669591772613746148,3451282952444581016025965843002555567424208001507583546923225300508135,28272909926677542588363851194603992080494975028945885720580775660976250344,10304583255039448706199281453080043,1238076657496366601402088529394,51428123599943099161979948487054204583819777657396703030255102,28272909920091306073144080651691591528448949401826711249843150829146971647]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3531805488240585516144499021683472485938318926098558994925408844069471278683650391022724605792633300215660567933073397076896477598927354916285238687556167507745761683514468734566127133992519657224357182927683709089267528090788005823798232161932218145003026383526840707080588473850716881686897670782691742527503805546241704966280060519612026098986717809598511316501750054248901003580180386288386926656708083145508293808978561092077957130390370054505820311732394324347969760614101030162307152331850210857566495350570917396257589452168065994419120576348649672475443478673496491294040375777694942968084479967659756000932834020360112902229362834335386721393389888926947918059701518205431245787010744024610967568562541600927560373849248548511947599660482381931067363718809737411621235082327232078708526638211592666462545225352242527223695416977745364420645751980561274908867547957794305125997145289391666587658735037961165458749325563019731052371399234446043995287854788662336945471895919610483805837368045875570321294163003258703706089951401275157884542074309294842470217182625903532111190541666341508870106812338938349421387899379402250764791098089483322593493478121188187612702318894455286642395307682947927327982705410342729882348133944179926145642556090448711557172722161192912213356882380752733213156282939312573436692769485163585841962622785208445868447826965901856300062935908243671529101135624861925405331205096515302970196327152081790298138016951749076458494602144896578566000174803581651908731538117059673167247244796509831912018356333491290041008678791005438002111969012369198216325018683040241211678211199213382871130005325415850920209834092456113959638208306063570859416513176018736872487333466385495863577988729101216135494967724896696038118987000370179495329910555020769319203054809385255587005690749332265214753005171820204758846125497415934572795504804645787058733508679857792397641368697847406811633762767534767282101318337223508698388048716140164243652177292660324114645578595633988587506476053613817786781684231485426059298244087828351663186539980355021072600143584786088430649457145590976654232250412781148016483406238262976544720014668261163620375639838639320374073786156207768457028352475551776820282768204836605948826978378433198691064387999192175339798018470169871223438819152615029610573890808390915248467952715485916468263622816386325116805379107229403716412801935031416777855258873896648801375190433842985562719488521798845497281032158387783761071072807517696116160577252535053710519341987123585468624202498710963656254061837512339588342659205632830273445289982125298096689793980086592966481163952631347173604046381964923586328187820109110296910020134679736485344845370544664704930083473210845889471435550940451564010555148455632912382497646883527563648319251684207380264931736022572013312790490000068559062659796758577328364951224495536872221724792967317803696121483540869547229434995701921511888196084354159904577712436609294726990735244156942913859966026112135991949336769590728387835291599139117640397138989730378568284721119407302846344520)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8276074915343749957855447611547261,1897362869031265248905307535721673090581014486476106335984214162610190323825942144,3451282950837741150265948420822200367395736737914696771360873320980097,17039707665120274088873382851348301961787219590,309521759915375181712629384,6459065545366626434645095509937690690089937407120236025056064706603166949039306486081818568629921742430805645,301050571432061099081244302,301049538324314381729177231,29856974723800339592247008747101841,29856974723799454220641849069543059,3109815400085126236027799641749,3119687488328099291270843735702,24015403058946036005546125238115993,1897362863067495810882464819207209036963629993703765373112097252791333308078431900,34683914569881133915805,1812555803146926324958976581278,3783299521305122741461758975648,3451289536069748407966483416797525512233873094698540913151090690530978,295010370147117773816503972,25962128096456822802554302876917415,421299992196062092769480762447384156415783877829401357098431717032,270822702007711306288635561,1897362865276095086712562893063973967509361868575367482511353212382594147377356460,28272977366043552091804242628819848669449468176920002130828635715423608494,1897362863067495810882464819195234953736734798897028625223028961048615705504784055,5298050819282429968035802227531811070657992047173034822658649579724472,5244130925948128688446468197357771809310717758327953677696442359226041,5338490739283155927727802750162367768357637674444494442182195849109178,5244130925948128688446468197357799060999907668965602438498333213236923,5298050819282429968035802227531838322347181957810683583460540433735356,5513730392619635086393138348227968116047089202553359402507478461718205,5351970712616731247625136257705850332005266336018115967620856800222910,5338490739283155927727802750162369763092176219040600332282113991548607,1897362863067495810882464819207209036651408664577354355119135123803532393994919616,231611677620543922226863381253073198596619884286577769768422117409416306138817,1897362863067495810882464819207213421691592995870912646274234630413257280543989442,15543196574248925682749151799460437790626647761785509329719870604569954349406184742596,56377825827973983313605,231611678186707739353374187775755211926137337181868037369379367071540142677702,3367337155829698736953710190280,28558900526089675608296524681813708,85080895838113426231216180445368458957,33059159596418252840655,15543196574248925682749151799460443784610416314670163376031216862371456964963887947473,3451282953046373618991199300506197798017521884994344943791923874668247,2466273990020326920764349259480,15543196574248925682749151799460473712875570167567396621538300018236062724236519874265,19960198792695831695346800077250266,664292329748109851069134687919590429302491,31732093114755835895516,411052931922660649335398109,20771693319791555742423152992591584,309522645737393088470425315,2535607091896906265157354626788,3451292827882920487938396687457649501584841936617811515467591668637416,513810151120622790387408617,309522350427382523064327917,421300393930582136983109409005438226767659516146534985866213760754,3763492480381300654490329718515,3451292827078961166011047382667095678918379128793395270678835314466555,18012849757239966663634479856525052,290176585582277488735952637,309521760167576760308506368,256317068218148217649929991,3763492480381408787072150281992,22717170333583424789534391629160201,653316737379972076126115265833233683106111614169103295747159367435,696967412583883564673603673563082477543180,421300393930525267031397588911750347919413431788749182069352865555,217631442692999842339888916,3525793483219698919139366248217,2307781390870665064049204207386,307091953344616543834382108,275659882034579010687377182,1372184007727142952826290447714084516929313,297422908529473087269969698,31436548934595548847908,30992789678531565876379096182628133,1897362867264242878645369596775634819530542113283098872182193899483384618830176039,252571494337902819915676777259990654761,37486918606071883734827,51428123614908875928248394369460630519674367320944044135063342,4107749086650343216,2228535091960331296396007841585,309521760167611957566512946,22068222378502171834438304261218102,51428123614908875928248395036265336707878976975288437773868856,257528208872217734170648385,297423793973223808626892613,297422760919513692418056007,2228552017807249618943146270536,6277847101230194836637025560308601634740064009501811842889,3451282953449089046937084445874204947594958184036112173992869798780747,253892933046530587659297560333320658766,31731696813386354171728,309522645665370691153436497,309522645737428272843038546,34831578539479455080275,499298908349729660140625748,259946208121448173377920853,301049538270257989645082454,221258367852090647583956823,259946060457416992473522008,295004613916182279050862425,285340291827831633759870810,1257880076069948437562737532763,28272977359450083325452512330948569464890306226893213130844700021296635740,10385802025136883935279261779664733,10142413171556249846133802480869214,1897362863067495810882464819195234953736696683283681515961993294349553128922455903,253908023169185266345754480522927447904,128627310138182612593645093906624390137673543360353,51428123599955156684308735176958971714505871997739996661325666,421299188408250972739729538153629814652704328251105636427156594532,3451282949230116449220292790597013801304186007064954296412423712579430,231612340956632332094504730345651529762240748809040157918422665946242680266600,2466237717670549623838492696426,3451282953047575200256771781299078829731335465165079395996868952366959,309522645665370678268043122,28272909928323248012940589610588016386417442979037682135513365288131141493,5149866562522605894808111790424899906361980267050694430933164512976763,28883300218163141336404689796865916,3525783811222792113367361429373,301058835699517911549026174,2476177510334555939558418128767,270824178756111697895530369,309522645665335493895430018,51428270743460265113339864302247155316430682492748919041073027,15543196574248925682749151799117143828080917982795294937320290931118366732995531054980,3109852884902137712962876284805,9024387426292149115675112204876121785485072290073067560839,51428123561032079569681989192799646223210310087783388063637384,421299992196014202283828703420561512786195381497124443355509333897,696982702600533162113296851814684260573067,15543233679287220627211723710253043123134551350018599324316661061486931870253407182741,231612230582628779941582671831662476601453010175366220389630864934781057933209,2297839181240535336191007432602,3451282952443771852394077947183409853519014002607548257402045502234524,307100955878227854523047838,3451291181574673605940814596929411393234613548821621105865884900958112,421299188236494724488689082663617275503850550425086433487200624554,166173459780907564964841488102499426219,295005056854223827994550191,276875449258699078823485360,24339961226686310358480019850043315,210377887775312067291455413,1663987281216199845492444405686,222469359995307095705198519,70455412472758985807693058785398693816,309521760131525973862293434,3451282953047280862337702613223172132305897387621618455249706290159547,94231502781,298640689669089370341253054,122303661740750168514241605513676726207,301049538378357577257623488,24340010752750362258767647353642946,116206239716780605873850210201652489085228134895000287513841943557725994427118309071696260287944662981,3451282944208214372572501171663014525076034434049524498000744213815238,28272909920091306073144081018137507418748448117377934905907046986531381197,231611677620543922226863381245033467578756685860101178903780118502578407481295,116930836324265823349654460733991725008458965884884,24340010752750362510993420037791701,28272909938199289199453216777634833623582035866820349484219700249807986654,257528356446190116398079967,232141652194069454333059041,156761216656802493769066026936412838266050244812770,33507798559815739810630911367389155,256321348637542010306764772,290166991869980949062918118,301049538378357579942174695,92815345651792467348177971924227897344883363323899,1043089252669620199629628498618741654435983191713086525803350895343794329915268488260341374975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 15240938544572670221806586175305311144957767369050525741408969966529023464385497463248511377462867609638390766477945662462548935736855364196234892789866155889694105291280608680677845710471108740624406841929035947086487821064556886570504710230092336793312672019108558476303407903130148817017832364942722985166490796594709042090408743241257296125954501634622506233715231278217721405750755843262359645588829676962676045586967995713046711498695594247202295887402292688694761174753071027933257879994401711434399425360390285230573085138091784885663710114994592159168915370569585912669766291127066276605374893061722741734499154581496760180370097048709415804749418506745708601603746897069298194898204335299961724956509555052623785504397760315310517351818551998780016474088648883206908473909994194755197476935621884068258416156669768269815249727025885935181247046552931639783116653318417793751707711745939796074174869537458335667264422534892062047630512413350879705318960778638546210637444882972491478602619843254999466293005255123688902122687056169213816961727343265893350219930819067266772085857954285371443294368497310329260028565390743960959446052202357855202664771808448919750025373726585693529250018354204253219960961137916543493924425883784497506841689971955672252550553759476900408286298225285569837365077279907774624355535887098069380110562618016875442935846665475372131371060274195086907529612414167327412703207176091032475090848914348214427988775680580417645262490408292976287443493268109844618711923287127845491967779086686564393448379356778210000116202158623887363483793210772684484541304353051064704592775033767909587730799005405131288903157449066313483738432482822999248647017019487321897112660852415099373397683343731939821342574601317049351670137462711746043804255423193081062812490467311873149033185500982922196507236006823367520042689145093736544826979364261891043992058923374215514725257993849472328921404190245773005712187662380700363773925370120479303937867780769306762507871070072296475954609613817474931156962918512641883361607410212511759558248431714038665106254158438556116991258364287713376768406672183576838981799755646184836801611763199155944415578186856356295692531193851767375357136129275983668912429746276966317557589640225335459879187985247393558246353567182527734772275459573201241215353899041411741775375096323578788512056497307261849235776157246177861497664218757912468192125624798165780051544517632491990902399920947644289409960021741764362192894701800219826955608575648839319578184949249238847106815500886818649388426892666189320951955726628010862235103057064385687170635412910747614260978454797714421350564823958629039442884037704385779585614482239835451813392336469241599044113251911903400187263889017518201798311115891930869223339141176564714592624564121387425937830125386721436688604120394686262429023777318226131735280040577405370677512468362176123901525338998843463742617872353254232730589625273002362421173779984531307666094971228636832314373543963442311685645596359820011009854694089089251543770059532825519563576455959211680705154977914390777714550049686991998363980641620718512820074013820251261162969456176070389817929529766815582901626535818207335731496966348114835217699033175350734998823225970144588881616260772606246223921594035077018124686062395848238499665773840134986426629534956359942344118468846618648511213937926737441966753309745080653402041905289583271925253471565254888383651434097686042709247744032995252108719989886550942634736821926772876982641450017002988030186074753473695784099054698768198784423053361309)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [127330231038771091405255849624856733305634427944445351897036805397646267755134553953312774,2080014525801965721247528984259043729514503,1546411905419347787575871218037343757410315,17039478995369703277633757246130580112525828108,100622078302701645912696131833439450345288663545218293726318207001107414270164240808654124135280222246,231611677620543922226863381245033467578756685860101178903780118502580286595111,29856974723800339592255804840255594,8544962683097391561029386028867539042869552470060581218616336699715570625946579482105252180861053,421299188506213939681085516280862100595894241649922619123663020296,28272909865789053006208911038584399095272427070375542812670866704025788681,573444107519332172927272050790018025282058969262305535877476623175195450118949091187971998357174447153466,696982703330749425451641064552421783806273,232141652194122239212691778,309522350535486475164623171,3783299521305122776650426032463,33507798548936882687172607150039399,304677644146914148392280424,4697654128798369290992007277328196577802255922409456487752269314113794333695468207882626919756503663040700811,8544983081804761528691531471112387161423022809537225638792269814471653994962349925663349314331056,2582556511927556046769603182739888444383588002104566730664397221920305307667848661282780929087559989369524715951912854015]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 44764927102337829065218708618762709704847199475364604167419950452464878681939066875818304066363439984234001968453390650742902887556914297074396361291202135851545972310623134423855434100618266199960890605216080825098952954996336162955370779297651958967752345748937438151975745917745189998791207556257087615713590318465399694750797332638470031213866646503562000199758230748324267941317984463803671816612207014549713109622264912888573661926200976684416876738824522930531607904484186619981113414968261685846572626352579134363979628610290758417743392651216078712228346084593310401859383724948570980057695869253259799848994783914662220176728642978231506465290936775964193728824030226358859595937018822102603433088047226563367054351804416806840720071267248938644057715640897789631100857948892224943365925874828689446543382593876684799559721650694626231199606760305417632587004890177774387736727911475829382550029025476118694504255431493586914118800208180182949938265304821451320536282860688974751857187277690509364753837451534544293509768600241376427236074954235383437064050118182251981740933779204049780364044260329057727100556815356804308681769740401623642002519398476056022485969544455570489784696205128704090999563663900421843583490236963725566784893762572628879718256546325930033188670071039086370382721902229382064028149274961102877507661520746688274992468133656096839853967500291170097230872406197896553587354382618871763081173679860416855248937433789071798153220808436305070354033251428244203438735946283671131141231223535573386777423511151961664578730343935884558175149652718719363260112363774302102363132425195066051999562278288749935403737618802742695345591655615337395823031510670089213510264137981002846638301130217099866962034067898826625847485487986680311561875674093925790033644424195897395918907445067092764515330388868264712341507831204848667088626044563003215649964099664326934070839402907176598798793601650887468641521898925660396442070013586299839469006084887037173469321915809663381531520626568363518310651822853580985214688952749532772080318696071036874103955663474384359905042118840544031486348326569220809124742652942281794680612056178038276427252422933423739713493440875132034198175656193643181902798022080127389215284264672236178995845409012733929244162718141865054646303582894341780988122896857605393878589315580959088331287562298925787088316254771572927235607300091692711393467555291787181997539565699208831126951710909302501838598145936155669151790582160300450429548677121948061295416414373109227569311075050854881258849996894105904690710783365206561889926582699611314324303416984209739468926869552067528406156227125026736660622814075592126849471197519183194997229081148942113835337265687393920876628899328579292866201766115060979139080583516329069877204442982422346292052440282150885419456)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2080014525801965701908995551081076813111864,24795162366590891303482,696982702600533162112558927979952511001251,3138889131154653661585979077023686343558736944697031467696,309522350517465499452089010,91545838260,28272909928325457552751445722216886572994919319196580494415030134309298872,3451282942601202759546986210764697155184602557074657953403583483880121,222469359995293901565764291,15543196608628677877547378190313891873410345265904448898563601030515365283477960172232,162183016791570212783386305151581823690,6277847101230150218811079097504574971699680415957581210333,61149518437970387446862592061469237982,307093872112330767941444320,2535607093520453959427827049185,25475964284228668315058909844972258,19797929608717460338546900405560038,301058836564314606005330663,23041778053987071111786897221493481,100622078302701645912696131833439450322250997091908966934566489816628015506948660329275511093437080299,3451282949229895760881845782726198887071150732450883564993258625704687,24339961226686310160317237124539120,24340010744287881575528233358893810,301049243176385011509764852,309522645683385077314593526,23319422840687685444344,31731822944967077962490,379619974628471217819820795,213349856354515998466567698872810676994,304674101200849982505526019,275659881097753318085010180,51428270743460265113339864302247313772755711021424106128974599,28272909954654937055606951671910571319071971526726565914603563854855054092,355440572648317116497339149,212694654236540526576022376203923923726,3525789855851890149130914538256,29856974723799454148540266781778706,51428270743460265113339864302247313772755711021424106128974611,256315592190391944733565716,231611678348534893279445817555344952797857133437791600338707062425151289074459,28558900509164714061609924083753757,2971186667128732985183248458527,15543196614057536636582365781028267311495798197624599430918228512272112128173819208490,28272909954657347756912483638065314928212385249033670250710867540613964588,4103816290599479792122311665905450514641462064,3451282952043042763174806544365606870861346309594100616001787697996593,28272990846016885765215819526139877076925818553076249014946116263782294336,3451282953448917293687834765216281875137434628083960418037470822572865,12489756784877173872121638020992757299627565890,37783417923224175551300,421299188236566561313427214562921713010788817539008379287919043399,421299188236494724488689077217768148373606932574586315764568859465,257527913670269359289574218,2535607095439077472669736936270,27585225986601521151314490605478735,26043881735236867899202532417643347,85080734143383199721572292067951682388,696982703574049205384822085774369082188639,28272909951364128293292589302661997103518888315665410673680566767468847969,680636520592132038016979820284234238829411,159656302084115761057560450806928974677851805118360749397118111869649059169518994793374582,281709381649680333206659959,421299187329248383733762965181237445582322186643522063932481315707,276871021986040802896421758,11330118039870736900258375333520554983353328520,2842463878094168635925999821755,51428123453277390592500359302143797195609752638564303638864872,51428123453277390592500357972672412495450059689669876343088126,51428123453277390592500374589807825980292438687944817907770367]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 355620787579769772212320538993968990754584322996099963728324662121994090891900296054660272964254566018822376193999927257458375723091620691607195714305996523240049311391053540999308269356513141671533029069923731625677405994749850214063582049268344206018590173466193395717380122704790836576291209408576354838601118512163762404956987964993747457097831216060809658610856549883914114600600513505173478008443563689129362008217845434290660077790242053570582493143875582362402817750402102801506185668639293053415050259248286428042051543710048377090345319800098013256277575617043883809680822699593129565825029191420208572264054012390931737077864185430872932300447376560942242193737268912250926525741450368237124544127567784091820948748924327180109164053276367629037633619462076476226172521759467966120303988565696647999647388173686107640994306341789772115548435899566475914372899992869831200435447452492180558829669319320122538514749758933881351753102242918885973146336763523310997302816696885801236074800469122765390667211299645134203454141241403515645406516160620607725053589256583428964451904717868526725954794772743811671535381127616016428519234609746013717635874203927056893293880631062227384802720639466081504299254354206527715917139217709447940822137930172489904804241147011489238990750119455530939049695714508688991530683525462142081332811935858575346585933485267245415805817287461570989415167022146390367011373632583239746840740302008395952202518238294265508412336161024071057459672532296683452721222453230927771342607264134150119011536709286936112285070883906240780858717624776010737921478997381872415436623648790878417421674876659370973924264155031001425960420870404400204860309932637341639414232838660591819529147743104610059893518654801803325523127456813907748852619497092396316321860307455220006856717414859897644437119936487251405034583099433723936461284287793150557119419015484693850911478359208903602672199010227015983163218963728899522576428647354914582048217827637459985796818197614960368532101080489499671517179266587834995159959334360173131256664423136974255375729706147228636862906767523022815642645680230119450339617632950198223423170503587662649692440146655678525770102649959959027336304372548350504030753711138140189347446002551841144735794493327360377759508007558512926816538773670365571085645718800062792399287082229064467335724212247217030666505724222234139640188055430364825071151469439650350086194988238175804603671601484142751290812183253838958450791528761343600433504799318024748513869593923462152097300277204824517482015255338964897620280239558917634917051332946323048212372750351400330422605925669562895839368358003479966414668723880947823977971030389193998975002263852022877170571882756688424666977738739552948265951628490726923007392197093696586783578205822988589944340612504056740832363182109064749204011084380356340468671422975953215386388542593500240549996901071361209370972062185841594592938103222379548627035240041239556207320249855064235200221454565422174441542581148086679039090376794913411678944218858445738085356)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [308312242935166704253445148,32026394321216353248422,766338757474383571632211774074027358971158069969659127,6277847101230150218811080882356620093637009562471418995977,304677644146914148392281354,290170534095339431124182283,275659882268902548737271052,232141652194122239212692749,231611677620543922226863381249418329313566259630984939602420527471754846807310,5244130925948128688446468197357796402219397540639726625642539933148431,646734719150687251957495389103004281086180669820927102375323378960,640152700921402427788875512372774879066249726358392782921928942865,673062792067826548631974896023921889165904443671064380188901123346,653316737379972076126115265833233683106111613283461421828717815059,231611677620543922226863381250880009356861409250165326552628799292423387882772,28272909865789053006208908844101563642194103760905926015793898438279996693,231611677620543922226863381250880544640087035628773516390897782032868320388374,35422018535405177447703,304677644146914148392281368,231611677620543922226863381250880009394974364465791671522472809178629554218265,304677644146914148392281370,3451282942601202759546985942883483679118552993280687735569115995612443,28272909865789053006208908843387874460297447004406882190402846496896722204,1897362863067495810882464819228166971201283933446691276528355826552535001586378013,12282968542810259510827164530449151650665404918445918815254698463943849549188068887851014537782558,766338757474383571632211774090953206015594603498874359,3451289536069748345109124738421247889167390534973249075025471530247672,11330063589374711770177359433267379972292912639]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 63668480611249864557939030136511009655806097154890664686903116686067099316079821297719441304453865707335652956222879454085994563519978075773153937657606345742612068797837080242983947427532102134836076020867729574557198435581102180052590556628114934909557423896083791273624756160375282062420045094146522005030595423536588276011071722581319302447965645745651765202930507164220021713731268981473872907606281847296750654371865883783457911756977728707534285991512131549409481623426704471701778593707382867168380819353353453690812148413659713965117846778003143997285748863620279410675084679217144859429037088391036710960979441400683239552985048940627481991091183666625915947904895513266068459912148796247709808272794843923890819086516140418380028582918681486810612919370168948473766482601208392538900790780466859211429520914848747219308971517891759372480151115262406069007147763662630857333249221420471463564721900826878421425417825623942612587550841578189467392389561292280421183407982061995370903860053202118927597473569861692436534871101086745952729888151068773303163061582425775977118322187725724561528327163704641497294223768713110438490318906667708649140342739770334277180642325942151607415155078769188432554082977081294112659510452293618986095527826402754350565994077012204899901419552869672241325268522351707034233919753437475088992643223592252651082860616285349791824083232437562641226238496647552272566067122809069311175205879697522116341329567789572324717257048936264828752611473143943940503495897397110662166352369479859490666847633862218962351090214470227405843023575880572840274861660060429004235274122194727641232607449998469890180885649335148099579723251994356355976263465840533292443476495481203548170717146287834387063670999432499677785799885020937512966324687891308842492881565029328966524330202490869643882795088330613179527101051854689102595911281413480171251903882537308461204344154393291955146433032930502830883797061532292651815957504727109761446571313073653508984212272651536306249937317178002230854972862011491126481776158648358903063314152285542421550019982495875569393661539850355130666086169026019236778493280610807858622367656277509007269193258810596032085996362293683984724030202325157504750261978737866380707560067008584397173872864445749111830094185695570212009112326865702331550369337610686980065317685679056317108149845353227448404316528933996338249945743369695659589136978744925233056053919621827597313571985333813374432294868966556361811818022164081647203763005764838306625637658680888545827753366421713309533859852177082139295827902851138026826354577434322283989682150971497803407801149223299280219451643830881039780642335722885693395045979546588314977699332930215200085840392965293260317325772188744272640543833759178545633293549876320996455319753735971100861888932792764572551364382932197689456836750412017387095562399095982292719221692859220232645681469117882010230294534055396293653020228504492911123933807945115048872941)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [168826885110894110680176104608479225345,2466273990020272877568820815362,2104868625655079711941053086899162293462667875667336592418323955772139312390153734,24339485793635942417332294083847771,3109777922941762106782305298201,421300193063170959434695725618746910288322776302897032075445970714,28272909865789053006208908843923135898546691848357230994926414732225292059,640152700921402427788875512372777881130290296759579421417872992028,651671232822650870083960296650679659223342023206151890930804631325,640152700921402427788875512372778205688462872146716831887364368158,651671232822650870083960296650679902721212915444785047297388881695,28272909865789053006208908844101563640864875765121010142890091377999357728,3451282942601202759546985942883491654486527702775925158411475261761313,28272909865789053006208908844101628984385624446591139772590451579390175010,28272909865789053006208908844101563646847294231605277644107269937107216163,231611677620543922226863381258553829649487849338260510031750372866467327551270,421299187329248383733762932480892949053922513151070513732398786343,1499385808448518006692769107720843707699904792684589232896539673225676410279203444197872805673,3451282942601202759546985942796370063958796961718191094389107222259498,231611677620543922226863381253438350976719230157066806214921741373011852699435,1499385808448518006692769107720843707356616811333730324127770808458142678248684721727026931500,2379064292969044462704069179399743298856125103000164971806507800700948046987011886,25962752079892577412447866098558768,3451287890564381857276943074330409572027566586820984545621036879488820,267797479271159490970014111742533244902086261042878508551129103376260147357495,24015492190628864552934718363150136,421300193063170959434695725618746910020853982456688568592495290169,3109777922941762106782305396538,162184314865784846490311425783475119938,421299188138474874076597312870614773871916669332016282402586273632,696970071039894946382862043457019874256737,28272909865789053006208908844101563640864875765121010142890091380415276898,3109834742898240070094595467108,3451282953046962103265202508340633597178965133262255468684146746763109,3451282946618621438960986584921507829742192432113061653919866739926949,28272909898699746827968402104390615989598107711786232878435781759457994738,33426678830961353567010077719668723,373638685839676736543193724719198120712595473503080456348315818714758462220287]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 609999842117520546482886683774788366823263394924373083338926697802095394454085761020415544734519052997333414733077205576767510472028951092193714589611087685437260665250741000901097757604723541584244386116212389411836601603597915512837359524605311252894955880715565179155331016886170660996699207050668349880057345962223265165907058552805876552850909008730953936708678561368289326347307827756675580448386658247393998088684237601110947031550372521091371451361957245932659464138677979097169606004060377732712791053336234960008479031867672550451390066808041869819929450776729843439807637964380609531599528323775500463302699269823497908542583243113466321564596365846450330371189229716765688521132137545952623648790884642686904952415045238866732299540526852754003980356799566047855057269384942621307822967021086090187894361969444298640655118930201732805951129857709397977248775107466790687928012118773214757726522901293462884386491715879431866378244561670266599787922745479615892023297423253134874400889282851108732766521934298245145937815950222099438332476780576680810608230177165199638730032496691439068091413528992741187688172196331987310122179437443110683084201402429239895111794027369957794682518507452779763033537836318318250402321731396303162155073252575195926833760705844942179439615716532757941244340197354958627006531945672795702847245486986201749892420419090343091073047826062998556996817451849971538039789877418541647783463855104357072856460303986304299764064022239225584747105570686345772097060944342397108213162806221318459071232324277732802951963419279325795850694969755292918293831620325974404184454594103208197247533691701707109113053956894239531216091973593138305932374862792849970249096431408047512338112199680865448800168700481714575480551974660026742654787463060747858837372408684683605532352213327941358724277127020224413897295920216562998996349099040438709046853738969900647896082428867291408830637013359165401612209200906950509161165845503081720486258159238577793782363977037960282641953195859659491477862894784903340886580770360207441726795637083909421558852818540651981655530423539203521763106966256026824811982193949404164534463874840981725712967642415531346598181803605509818583049325689787631247425237564148073132514797602576505951317236898823829663345060717024449215028635568914160841368012767812128127419405224852288163388313633609373493516232944162629794251311128761940661779835431614090390483613689377435933067634137955380098693474970133412211867537829620847935305849314118274015741426066397778056848377649960210718966345637008226400030891117253751434313818407443409733501289919864511604051290543985835647376036497153065501866107993589202940098959671017216066388513453401870720972777887677560734454661660606261812241468198455653830253389010230975890636693649197153591962515151834088733820274506485641536765486666239399066090952944455182950108901676846803071840896332850782596810047750884)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51428123513141593917622962369101539332221167035220247576487997,83085188219282875150287780710198847550,6277847108537792226272334273571916890678481392947094792256,301057655846588688633407554,232141652194069454333061187,301049538270257990450391108,20771653705709264943968912407668918,421300193161421298520532087758584579822623825340657611735097583980,19489294688002412238471734717642661172116388881673754369120000061038586489371739597177,14419497433785597622588712560471110809953246304041671034962266811697193233726966328384169047107969,35340392578510287794425497001916563277408476777564026992751195204149488015,28272977359459926384949918810609729250639256291148112906264892899163285913,231612230528695712928091055482515375243749640823430902918724548399473441548704,231612230582628780141910402126665325027466314815266613870994495301465251162575,421300193063170959434695725602129126164625368505630366016648161755,421300193063314631987911951503469217647146518526018819490109630942,127330170322957515750030724349421865093367833634703334673132405930470257303784411787864546,95279745233216078525695677218779947430029103307076698703737074463275623135156988875065924173582077821407602939156026448061655916963762416127]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 881299998589546167791304121786937657674047834114070912651227653175152122218862780324336381604948729248417748977945832408888134062071383475003539304340972297688873329517709747749538044879851924806307632304866238238045531682613330240848553314848116697463412153684019812805950420058999850861006646762645729363206593481292537472347140362238636279066604201774684000573023755959051025010550942940045018531459101439627489637826639269471802555676053924234533536771793818806674453267724181648975653231899209347752211078668992123896228506634493924319253119686074592331605032685840995167275830259728814349008397727213634932354759152738494777266201039042908748714737720490679752227196863935146612914954189344321299490970350620341279372890161658453200808050925712382523460386909128134945322835743836862898930731809224030581026971918495676617392379659442812769093800421183468572994452096901377627199714138978004250782988042025651941426700403476559425472531941759702455717705415578273079601457092484793705407757381780347272445764620516872932028006270024531429763985729772437138976108819233187236076698634247361934161421485470083141721830817217163669625781427825211977625167381665866301504271874851700301580082134402460930159169103512468119310640489735160167472511588693530493464704979696892735431250349655165308332018759200265111479827008926783535274993557608387836085068286137781172204461292758152231238012861263450785119072613553384826836219051671748593252333058960941634543044061089626943730159815556055042785768267601775590711877661815477947953956244473532170247552938924611711738768868818128777654891609292098858436474654626642107528802975916429853589758717278737940942644242805401485432373954441521239516107059143874980223192979513449748885031906526264854660804501515483855998486057545350744026453304606493940505759627731874395958818057660516840508345717574236491337831041744993631019922307342342716209187516778518338232423007494572129933282804695783638267498696339969354177498653208566479555733048694163666394691260804278325817218491731319567587850365440303999865586977071444242438754055913612695050018779520067216619852554012704068382619800943415460664664947962930005293438913599682126997230244644002181530441506409373473874492146969987706130175812121096085096318831522053238732855418475052801580244191638510333846399009039909303354287338587319829319298527788370692410589068883116811020181101001636663453883991712139228242620364607718216520455208439155945261125255390731577164736750736548916729680141911377152892987519446666817889876652143467122607895004721268420775873954032914668412075552160331121223289365103163565240939567585379502807536902927156700851377540679553899558454987811693887982758764833528451527281516834601065282711909739991047728087749666608137724078984929516312484575954965982541538374726429724744884624245301221851981862839676357764432159937450653637223475619906360148233917)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [127329866573392112159520428367380514893949927641168001056518836016090775782658303691893301,28272977366043551552279001969505147942960999473705757088185287728887147161,421299188138415009873272190282833938635977473416430094911420672695,4576211408288328377,33059411797997385591482,297422908529495077502528188,2129510768263911259776335063741,1742414548765372492122361965492034667031234,51428123599943099161979948488596569042850113701605171497183985,24339891873029890508270741239016179,19797889998264751588655474400471796,309521760167592153471822582,15543196612246407616715940058988914890672857730380614374297237040801676141774555228922,1897368297558592141688053077021752936116945551627125647222457815070822873737112318,421299188261080506579712024386182163499184716474401577988487293695,421299188261080506579712024386182163499167791512926973180041407232,421299188261080506579712024386182163568520239006759405045410605825,421299188261080506579712024386182163499179880771123119471788468994,421299188261080506579712024386182163499189552177680036505186118403,3451282950234771509901000903771604283547669605870339637653058836409092,3451282950234771509901000903771604283385370714959869142092683785546501,34683500108955326229254,34683752310534458977031,34093276356190658505480,30256281531265033841417,34093528557769791253258,32322316867520503622411,36749337333016076430092,37487819466751489387277,309522645737445873887750926,302267762221753456221334287,276876482852898336198142736,301058836402119036642306833,379611415068972046080715538,4090307440055771812398194141972,3451282950636481477091121041587182211638421670349073562288086854839061,3486192698523052831414101715734,2535602256783509215467315276567,3451282953047378942052318030104659226629714697934300091390456274791192,183030494195375733238863416469829529600751378408013177959998508687941536777755759475600154,231611677620543922226863381258919294321677107738489726049452693313990219967261,696981374102753593381905757600422527675166,231611677620543922226863435148140468773455546325171273717496047317478861089571,28272909908577394192341649478468113102425016931884028793523913645378939685,28272909929969556039283925147836089716103803164767441824219707560692722471,28272963879486592319222467837697946638226932179638067112013828892119706417,16950276013910804280271629165074366377573133107,109625290238385477457649492281969434623558860057444,3451282949029028505349471998250786518304897588042084628286072505150309,231611677930588246216383934031893126749627681298999739610060767129045809671056,3451282942601202759546986210781037355099045804729477816987187770076050,231611678186750526288783779911987175109606893240802986344812472214258736606100,3451282952443771849399826333777455964529868118401765990074507280165782,231611678186757110315685620059893639413799707603901784431418608981683494366103,1897362867263905879312030213775200653605104686829118284075429097451448407409208238,231611678024948059350470349007753255262939911688677264879770782973553248480192,231611678132787846019072908186421315611015774791369742377835920393074398637055]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2821390060617616227425840984399625416060598714171602807187902108415337839666809270582403094341273789007888892667703996920680603842184425670868891968740859315043228660532607868549694917090010404242579449340269674906974258294439260763950742535271321240097073511208586110135691442131630274228920880472823231264370369174429681724830115146867598095810471261658340357736011905184241625203924623654725807046890929687044432929209197826974557503174709287681932220367990912512617091664755323825997844185827150842389225223798850110526863116442059510493379578764521782040187051468464967947990972772375004010645657013605612678915217205489451821747740792249774008841003665226280242448691304045491313460038458217151560075960261076016927746980957325009189705867017408466534172784549589822342638575114695794443933677577491746356542715124622096236492493045882962288187492765373988687810870973141635484396044587131215126698771221701677419839348688109875607353886725686797395018434918385626346505179945495744212168813597235111574490708615722583264863185723115910911777245623083347733181482197859713413884823807510800115666978461292531999606937800208981538666699533690550533857453035820840250474868437193426487033063239860630416947098529207501015228914639184421682952335760465732101107891379857598175159562984082435017385733276177368275580671942904489000558048801348284533281282026135163839849223878221078067113479385445434009175592003374249630980196124482814492356816952581703768105542510081125950303236153386367341902576313327584776992454417713476428700981798295110035078286118298349008027746733090701361607846888209045382177589754212952640148359975658446604214077252246520312293411470910451890255896095181286882591945216058006050801762310913682588994226101072547008504525111326409194467137686541189936440934377539450373001340944814584476043834969463446009037576630922759339409594106195094930000949029581749368389096436456227874983288774516219863461692703097235347907204128232101188390842499815382942009111024946867964307229508189172044375989776709943361629893216527423258511882847039223735205007542048029166304244055072750642744223044052067873693541751848664154452821978542959679242406903473969143430346574521303300997486352990310908754890637554077221313538015988017788177560137749511066956213532793044539384872989271953771346099166376414974606554396268723896334663473496338695765680360328538494430023239351016533881374687505438381389663911273543199400670016366777861774481951887623408092762283872058041599972266083312920331128041857360797904330476502817056289995298170476587065098840120028879588816050820582987604503159244587118226100799422316359244934754888923388689051839283514379227296302461643258022908756144912992133742934914267824085764675934625305373773823500282666235726166943410395264182115909059845072267238446365912065588280449352128873291674156595241975124379485861622482445375377194190591848532976606925414763375643918023928900962245018412168227699899356425672858366434750298857948690556544)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10304583255039596334212659381972052,3451282950033364783011340965180352721657710561200125894308340953951384,3451289536068939178482985229196146291619621860064239988992994553277695,5174360963117194438887455758878790776087784707,28272909865789053006208908845038233058803625086601937902576531177504419100,34387865826016434924831,421300393930426491808480173809857093286070893195238114946548935968,1257864355311818869322107759937,25962603507745050016952017342147996,51428123453277390592500361960600274118935813799258064444894621,305892030635161947978444191,309521760167585556402056608,309521760131561157966474658,13203641920893782702312004390577990345501224359,31731660751601301826986,4103816290599479792122311665905450514641628587,64474454428924465145944010310200110509,309521760131561158234910126,51428123567026429025843752976828877380259470663039959310446002,24795018251400669212084,17243083781366413000221106887877937507315513512888483462592891453327430634028940209591,421299188236494724488689077217768878570077732087406080013290614201,6277847121326288381176458995679544703454356536081700007356,19489294688002412238471734717642697099115548442487641111064089579319568402135995297234,1556422815785883617108285586996306296209372847932380958978637789494711941307842973311347633620,421299187329248383733763068635718513221129321629981318541803957717,421300193161421285001508121640991757703592052473859889795919949270,51428246223531611259118130566666153024935071055372685625011671,23041778044314926414897535674625498,301056327482821820817911259,51428123579000512118901802173916652346989723624267906682891740,421299188261089491161027516111871820651701093379182600608843476445,28272909865789053006208908844101579983724706592859545028483206413728525790,28272963879483981044900546978500190937197751407761422144846441552485985776,15543226269498687329779261798131169441214006074997387813296150286873252515259641409011,231612341010570326179166271608260564077463982337904334214966258562715691691519]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 751959553954490948375088377036217998202347411690589397901500976666149798923561300943989524618862014943334096711263793819135558538420711909013274452357433246563213735117070077663855934939750839757489870673226511006800185945048442777879503091333290383995943580826448683912455497614691673145671673872390265115506257556920116773293308435660689698438111491508401023716896289542172881894607641826460885550725343522018854617049952568422933686668591311559264495007839814450625505100994316618290843185691858398659474427888806619623939897712075184649858064570847274226854076163342261120660020593147766171600760055692638796377619679538281010375957137720271123556912487118825921731071915535358826092934098155365361287879934300233918030086046311550223896079997428687229624380555099693959948639960078003527186184613075051641237678322514866284051972996440386800008926907258723239116647190626609273161107984854341681317629487549982307751459501369130892419370356980544036373633322930197874571432730885698667788227555437501907727406949914377615671134770247175612872346024200969453176033500460792203128195311861146361642312997226693626619714271269257101852199444662004742972013693272421841739089915259555801699788671798643549359780604961924456294767826221859453673719967272340172380222008819051353991231992693191288548277440003430975227516952629400358983103424793157452789003557363468794196195264215914496712576730096483540164236267808128984128352885952172068784704510829988004960183091394997844797965902015474275516166018073254544531521122441990776140574369741039468393183658629045895014788637166222084835451461101261752246938426420165484943198695920866590743071974132367280314457040142510358729532440273610769273093213000693481110812479396163194962207263964071420071028986481716062423958298975222958700809125675757193986166116924668062015540463626375773172345311223407218235248853174484922463777691580644634879113674850828374311453567941234560177993485408362700877742766062658397655260949178585164963805407562331971241650933812490579847607567552229939957567128305641250979257691566267394977132574243131034155666633318077184416799870771417693223744632338223762894866819910520836519240046856502547025594182810231843784154696430988180113022079034724385514470704341789028933516706407865791621523093598862158613299265535366845873871618086286979807476696677244839966051168888955274873199224074494391849094243910244215254534604619297537838169067699979590840265296229181034617783434916224247014071230236749270295031889441366509996908355326046550278667776099683659219152849208652664058371840366702475637881241367864254061670847221439016409493750719095087176080014697525890803877999127383347987837819805517054374752712869266367329792192040367341824672788190931840992607387010708138118093838316099988868115848440784151852934549324514582221667594245581613090277200798759909862441894347564997228517603047333970268007524992568980963602387681548476545310573976552413071250)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28272990846016885519917757764680239192513337799187915039507986280482778624,8544979008233592801203754449173150634145321712924073979306525867934067702456613134372942658842159,127330109592319838685651126231063809204888211675816187933898359829706841541335065545322036,421299992196023181749888464488091929781427462142310661481175101082,43204940484966876809023267388385046173,3169280050826692269940902637215,855670265427982608038400026635373774668345432648859527738928668400011124145933120756131960245469175525025,51428123453277390592500374589807825980292438687944817907773093,29856974723799011426673701659520687,51428123599958080668832521265840404757647408508346295485640396,51428123453277390592500359966758339781684974657788789394255565,1043088257841014746240692681783831864519692591909676999427066145770163078378488419017617747667,421299992196062092769480762447384156405796940747995073761101229802,421299188261113437500961022747743903750029052235868374003885191087,51428221703602957404896396833113976111516304514643909705215927,3451282942601202759546985942796365411660811714512635931064396241350585,3644650234838872560057064107963,51428123567027525731891126315813731823812682964162100415344573,231612120100673533953086382067076035740780459283437226588504366245618138394572,28272909926677542588363851194648604451286741057663600017182582633374068690,500954137036069310561805299013702625374178,51428123576011376341165676951073028773591111231283840768978916,421299188334685196083892101215253424393110433403519576545078194149,232141652194069454333063142,51428270743460265113339864302247155316430682492748919041077223,315254232048581691015148437581365206960544531041253347651890869960865953452167766717053486551201360222849070015623167]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1306465876290532277193923244578597093337807925625886217017569592809955401997853250389834138645140707770208763256336965830498840182676579009386814067285139137245316972227938973027494053038252770494082878909452154559794505418399385946240962371187981807305283497857402364393335800737667705789328355455052539674221433479485637272225184885268103023337105559781511646905626493965247852112512890764399284660343388608778974453419743788485582065719159778356917672264081674865507166736354257548919371312555160317978326397936781702906749207219723328833417431858554490700424696821286603090489274695208595078044099444634949960380090011954491007237339768910760083236436695407775009603097714046533383869689858283716648518591570242514887936661047648083039967925194288293869245335484916375058367285132941519404951259778083416327594931260283751667913594814699132804410540806767041930506016275663292263975336732810499546014996360566233571705225254333396692682222449316876670201440783235021052937824673286650199198419895463442360884019555715096934473541528852070375851097424996620434076580359682449719578766017801565268349141159263233580604052791668100453329739518019267779200314595750414591307935583799628414495550572131842578814613453471610063391623293054736543849708605122142329781857693798115621929850089970963543426744402111215359459094036612987172552182767100089154587151665952368683748137473083492712566249501208250212790919803599331926180591556821729214644706122312327299037395382140533543108506918441350975520385075042954387588537792285291729590771571864917708434670736344258910457376189747101026297618955686187084498912175907200969416809610140052071094387563542079047249891584161858155613987164959091027443563734296556276066782207417651007414529423440790156297603200317436936569558027336631183921231186601782220174193239287494734981187321735974895721285787237180125250171388346441439912250624308122728327692964706961986978009679739946805376815103337917261789838792687827673469076357528195660828684441468590525564629086470866742519229846417378806751958045120815621530514476851605138886525000328879531480156221245991441278670053702262965893797673118091741455080407333053912516745407380846238056007427955882511426363854938557384724526690802691294391130016305457478015243747442230488675305378387946583661635661886415274770398144541205834920415754324195385728748337749792049721252548964290999821597035373967026186436580010615400766626381534592322258232982672660882370409589413888774800997849794577513846961889293256873474995741374743476615474017025762140751139610156066729517790881079975325349208688196678449786917262006175079219727102903196583900363206176275552055523373029086936040872914081244790191205998392777353397975539679130577709990395834185061474970245839795557657487705835470160679487161545068538592583891885391643560246041766203865105382820975330008591675694709408419333064579378358613445416)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4817527259872215459177427962882503084426276922,421299187329248383733763068635053412445366481501391957514867617947,51428123567027524795243492429829704841773381029992969119117468,51428123576005894728776561782084620439748549828886753746792606,51428123510148438564369273194649079500640188202511887120642213,275668145761621463546245286,421299188653444267121558698789000785206744961447782804226778771640,85080734143383199721572292067683250364,51428123567030448913571749709895124325763861711388304328274110,28272909926677542588363851194648604461921295220406472958315115589290340553,421299188506213939681085516272219278650192883856492550418217218554,51428123516134749270876651547611372575446083451022586816672251,127330231038771092068039254191132453618028260772197990319444584777747835948587556356927999]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 398315718124255075963841494689544635515902967094889060434980376199942186509361298907486315821950631890898245944232194620112698603549545795887688284535016824951724359967447047308978108986550487725604744240173433163274819231016512644288664150543752306000133525988128892045222479709122706972766712104210877646511654208127078728116860580908260939589120075763843283598946696952053539098785113031501292427961982332823515989069748642899690156933457114864421783113209099932104637900906736730287117975959932013408816926958868628626183320550479876605181679520452754338046222099148747800683196158300704996070933089956787961788901052926260386575917257126488919411456322787621700950862905893091528413192435574703695170489561201579256284350471611485255534867349798720947342878993493397631164241935308807821235469060084980612322058907841653547405685358520234762813010664439804622642462636780135165368907548968295789469011635888496900346272787019688489346797572528424023423697637726418106851076973726811983211086327874203117558372752227832280758445877775952189705132816652701156751072060881225299119369301956199383353439044367675913319979601489538143817441611069972646703161258433149909334665819137413952099762506259358568754786692444453827562426521033712640881475805072650846393474506193870767588396082302657582756526834943062199040005851471500968470437868124462302667167354464520978623475188464766047265591651965562823489796499072944628397189061728003351355963691284002795173752003569238983357303157057276781641029513173374847596630920591064825532728933437114862540291603933481010228958671024306505675461779026932031288377176901841361386545217225219341951866166910946590207597433314434726982077755250939279584465344389482820825034153723032802634119026469306824986055154438791800121703023767992528389795201355108736881867206213533536397707054931772338070235240232086391878729592140940721461819046987774780655680351506334176676341062356753648429053383935359472031540065791432062109964935477852262051050931088806649456432588804290980170457413204471141948480730688919098294286720659279340861460687272446122445913671047943799305742922727490839257315391996194968933020463022367968974445420079303235266383562251281114673726942227840927975419213351655434844589475547831447166066521269624443697184845850828790980228118270235124305495430280809812453691420262278602826238677040054872439761200109461821227134514496827049166739009291723050940406175117600471754604940896267502143364654814551634315753542257244830370069732639336279378971282514021776002546429410023562515276059673937858067196346355825615101084067763436379804702489694972961490949505053863841562532110985179707645114909446781609184581113801440409812857587825277151512017430053385921434716395682531045019898940892174863182987271429202405107790906008974268559322613898530464876294854247573212160411925237462019180798636238701)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20609424076570948671434058542527020,1742350739330183676772484214919250819461679,231611678105860810045744027882819125301199418455993999666852495939292707598905,6277847101230150218811080882485475870267421947495179006577,421299187746135063527456989306642567103683474215142375474592658035,281713662087026933195387509,3451282951842249016535618798221221927351894964732076783893157201752694,37487819466748268163705,24794459805046875271804,421299992195915427060911282856869692771014275943327383545164083838,421299188211974795834834855484034595651958793044611368641094398630,6277847113287672547597768757981567647522489515109279249081,25317301364679599451230120438113235861207489447263823013807730526163907821084489986754,3109858921414632362676747088589,1897368297558592138395035093568796315670180994368244931964203272203727557922566866,6277847101230150218811080882356620093046587635925957653409,28272977364398046994957795927350178760403649226227847577926565965478147030,116927624864510736993825056350118555644970656576477,6277847114749174184928671676185252480238772534765211792350,51428123453277390592500374588266303376100289974427947965002723,421299187942255580642438416412965519150864600744438810802094257130,92084773511345073322070761314972692480767609451504,1897362869030982103637085323799753653194465132673772701048666373250712506574222335]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 117747540515540932291146172840782165833063305130726967650930993677648977461364585932951730161068020759509141699414286106647588036209176136687483917301529256166914382051570699362978802838117577011010534647320193541348491408521943289546260089252470753593459404911364326651743924283799282404676851967287263520269377214428721884739277203513143063219516561920726601358165049717750369814987535306689224537395635592530549198687931467865984418172419069251095438825760912629411554691231691888614316432462061909173492286976035803192018677136282867132775361891399129058609635201253106335041914250411603616901802581073707599530030212056829951942075042441759721246821339255624226857024747605838227047645634689964799395369166701531347226805150747845212278957802923054774508309785179570193959903611451163293421396195584433955816844508025852668017000266895701299350174002895289328472890452377963278312060540070160927883957212130744573917052474884539877617250487338895866218136519654165813186619444631472593270545248892411336716020323985325486676160218194249165718464120877800055583042602118969666092275117109553203213537134548490772667297706592867202410407512685367551192794200125823986877360524559028245984312787299956168877679408855629919982995478853067641348747613762005478894665787120622983845557024271552454184697763004616971286975547589855506678827905547903768974038643530277311132862208461542764351099878979850942311725467340972567580515189543170543159357496900915105657365655144551574790241279741531453572962638343650941284745152333850318910280218961058860075452231954386032907323827264227553139002910041497631685935331125143866244738293310544448492667367330070821127741285001995797972644503472615209322369971125482742135560545674687915197073529437144190444407379197513277426229979801086551687265868711465662395289003820193441531168255673526592633639764480617360153575144577354318802442317705441766822233685234809849317713110857666235603048761039825597458229777722918116491079454838622693691536553874901166734208420682989364118624123932650100926032192659373414755724800370682499477800093231631016893197624128846990708593331606005843349527163560606988079646788690476703951653840946825841802435002413009399913630854159297943810000902143280656242516218381389762910725769898990325212685069372605169693636015993744534283224378997801788300341466255845724204829546286639262418252585753586387806256943462438506728163164450661473686072129987972415141201077874138021843278482875830592917577749506049190785460050393196409763435474620911004980466839352794965955371320661478752553878659337971983570126384602848329044574232726967147435926867195444190352164951940267803788976121391066323811789198129214537957482629988657085636664686655232078086553889109024430992126050206412835724061455811570193433025262222025242978556535736009105837202121802774125990193163548173439745523449152230203973368235587424890940977788685015920732743979089919796891194738650642624777594562697071941390490975188596871266756832582512180372145193648)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93547211605759713334010226327395917843158944101538]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 163 s18 13312 (Replay.Compact.unpack 163 13312 548682272381633443359168747901610550772776059399547457634729205505430677088446867291927144633143586896424594797951320844913855818293527052684839513935857224650048858014439713109061289453226953587674985507074722077644524440868764980436493822623250195137055548488776030115511016091255660537561555475460011117895814579299657174430331719833999865650609803879585670463126178381641417302144358941112222045883352251136298007053401212338667150329167770474598320315755189351508071587499034913879349337056815190999755534190465366868234083176125671849796359863460767622760696457948379534566244870605193379780456529973944272735148932995531962394549114875285139179512501411881909560275925920791584281087160112882350657331106526780170102377390110756016573729619898924942009813881110547819195981503453677895617933292366236884495788676024478095300866946034789905267568968021789194112908)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728207489712460411985842823901940292058227433787651206963789824 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13474
  rw [show get s19 13474 = 116696714934482728207489712460411985842823901940292058227433787651206963789824 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have bit10 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728207489712460411985842823901940292058227433787651206963789824 : Nat).testBit i → i=29 ∨ i=45 ∨ i=52 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728207489712460411985842823901940292058227433787651206963789824 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728207489712460411985842823901940292058227433787651206963789824 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728207489712460411985842823901940292058227433787651206963789824 : Nat).testBit i.val → i.val=29 ∨ i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
