import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600842271574514024582) (leaf 44532435656719))) (.fork (.fork (leaf 44532435656713) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46731190542357))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 47830836387863)) (.fork (leaf 87421443301523) (leaf 100615582834835))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 31338296188951)))) (.fork (.fork (.fork (leaf 48932092846103) (leaf 18143619751945)) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))))) (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 102815008776339)))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))) (.fork (.fork (leaf 51131384569883) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 35736342749213))))) (.fork (.fork (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 98417499201667) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528088969251) (leaf 55528088969221))) (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 99517413499043) (leaf 125905692565667))))) (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 100617059360931)) (.fork (leaf 127005338427555) (leaf 127005875298467))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 1384489))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 128104447402149) (leaf 101716705222823))) (.fork (.fork (leaf 128105521160359) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 1400875))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 97318390292645)) (.fork (leaf 130304007577771) (leaf 130303739125925))) (.fork (.fork (leaf 130303739125901) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 130304007577741))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 61027123585063)))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))) (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651726) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416572945) (leaf 62126769446953)))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 132503030849681) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301943827497287824) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427)))) (.fork (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 101716973740197))) (.fork (.fork (leaf 101716973625493) (leaf 134702591025317)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 105015777091751) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 35738222026781) (leaf 68723839311901))) (.fork (.fork (leaf 1564735) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 35738356260913))) (.fork (.fork (leaf 35738222010417) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 35738221944865)))) (.fork (.fork (.fork (leaf 70922862567473) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 125907571875973)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703)))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)) (.fork (leaf 57730333745223) (leaf 114912455614661))))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 119311039013063) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132458688581) (leaf 42336231399437)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 132506252353741))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 1744981))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))))) (.fork (.fork (.fork (.fork (leaf 117112149942421) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 122609976533143))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 1843297)))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690018337)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005126304))))) (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 128108474179749) (leaf 130307497435301))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 61029808136231)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))))) (.fork (.fork (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 57731273498665) (leaf 66528037642343)) (.fork (leaf 66527500754985) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063144))))) (.fork (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 131407546245323) (leaf 130307900137643)))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (leaf 68727060930637))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621)))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 8855504637150434525356) (leaf 1957999))) (.fork (.fork (leaf 62129856929895) (leaf 62129856929839)) (.fork (leaf 69826572574767) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485231))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225)))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 70926084202545)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 8255332451))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733)))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905641238745) (leaf 9445854497302812360888)))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087)))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 140204310388959) (leaf 140203773386943))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3211535)) (.fork (leaf 3326223) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3375389)))) (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3359007))) (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3375401))))) (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (leaf 3309867))) (.fork (.fork (leaf 3359023) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195205) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3440993) (leaf 3490145))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3506559))))) (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 10200743943)))) (.fork (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11543085063))) (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 1695751))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012)))) (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 1695755)) (.fork (leaf 1138767) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 13892714512) (leaf 131951059927056))))) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 94568603549726))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806)))) (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95669054717996) (leaf 11543371820))) (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615)))) (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 15, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩,⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [24, 27, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [27, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 31 0 [30, 29, 23] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 0 [60, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [58, 54, 46] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439814,43759407111,39464570888,43759538185,43759800330,151742536912908,310099059052557,327691245096974,362875617185807,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,433251877556245,332092513292312,340888606314521,340889143185435,393666775060508,464035519238173,94568470122526,367281180872735,376077273894944,499222576205857,376077810765858,393669996810275,499223113076772,19596021797,23354118182,27649085479,55572729897,57720213546,62015180843,53959954476,57720410157,62015377454,62015639599,57718050864,62013018161,178140481753139,230921334984756,459649822396469,477242008440886,512426380529719,477244156055608,459649820430393,512430675628090,477242006474811,512426378563644,398961164933269543421546558,55572860991,58794086464,63089053761,55033827394,63089512515,63086891076,34536232497912903700550,178141555494983,204529834561608,169343313154121,239718501879882,459650896138315,521224621297740,459650894303309,521223547293774,450852653797455,521227842523216,486039173369937,521223545458770,21745864788,25503961174,29798928472,21206896730,56109797468,59867893854,64162861152,55570829410,208931102888035,477245766996068,490440443531365,543217001664614,477245765029991,472846644777064,490439904563305,543216462696554,208932176760939,490441517404268,486042933760109,486042931925102,490440980271215,490440978436208,34536448719079703908465,244119770468466,244119231500403,512434434576500,525629111111797,543221297156214,512434432610423,525628574109816,508035312357497,543222907768954,525628572143739,543220758188156,244120844341373,525630184984702,521231599505535,525629646016640,516831405510785,31947657346,33021399171,31410196612,31409672325,33021464710,31947067527,31946543240,33020809353,33020285066,66311590027,67385331852,65774129293,65773605006,65772556431,67385397392,66311000209,66310475922,66309427347,67384742036,67384217749,67383169174,60941766807,60940718232,56645750937,302267762492004626020765850,274910391472283,266113224183964,266113223659677,274909317206174,274909316681887,257312835670176,556419732115617,547622564827298,547622564303011,547622563254436,556418657849509,556418657325222,556418656276647,538822176313512,538822175264937,538817880297642,279308438048939,266113761120428,266113760596141,279307900653742,279307900129455,560817778692272,547623101763761,547623101239474,547623100190899,560817239724212,543220758712501,543216463745206,279309511921847,274910928015544,274910927491257,279308974526650,279308974002363,560818852565180,556420268658877,556420268134590,556420267086015,560818315169984,560818314645697,560818313597122,552017925607619,552013630640324,3723878398533908715133967536326,35421856170492501987528,35421892403824187412683,295012731564574974149791949,2525699939344351588941450088655,218841106616742743149580498,309522645737434884140306643,295005647204103767823323350,251482546378130106297258205,25962752021863695240977312612389086,23909610725211147210977,2416152803,4026765541,6174249190,10469216487,36780085481,38390698219,40538181869,44833149167,3490025713,4026896627,7248122101,11543089399,37853958393,38390829307,41612054781,45907022079,402469848453376,411265941475585,398071264547074,398071264022787,411266478346500,402469311058181,402469310533894,411265404080391,411265403556104,391704363136410020340699401,31289353326164871090442,394124871286943072905269516,33945864629959086248205,200133935993102,472847183614223,481643276636432,468448598135057,222127925072146,508035851194643,516831944216852,503637265715477,508035312226582,516831405248791,25962752060549764190503219527389465,2525699939344351588937154498842,257527913381994995692802333,276870726549865660946780447,3179184782133857213496648732962,110876397860,461828554846805744978694438,473913975381508598435877159,2476177510334555939557612818728,2060145022143449308805405741354,2476152119350389026210031046956,116243075374,301056917940763964056211760,3793203039553154290014651683121,291385511383846930658562355,36750364204313750999349,461828554846805749273661751,295010370147117758516138297,19797493857452180194914308276293947,33650536567599694778684,291386101679666085457367358,102823137600,30830500685095895032031022117589315,102286266692,113023684933,2436495720376259463441191375174,297423793991242605182685511,309521760167592166357209416,308311653576219430940381514,28042366043830084112716,229723062631056051436032333,102284431694,3773395991840173693419877044559,696981374102783336584288512231770890441040,110337495377,37783490022612003590487,301050571450086497807700312,308304126367774272855937369,2525627403204806843238224007514,2198811231504886504404969623899,113022505308,27747218134252147839326,2535609513438380717716632736095,37783417958417406103905,309521760131528172886528354,3783299521305122794240196153699,170161387127468202615645079795671437673,105505984874,20771653705709708188292620749050221,67797605706495997883648211980384342385,309522645683378482124132722,2535609513438380735319826698611,309522645683402684265075060,24015571433298488652639064568369525,105505788278,3723877189608053071708579172728,170161387157184808187556202357419348352,461828407236833154376339843,3763492480381354750471275680134,309522645521242297663721867,10304702164991478401066422056653196,111948763533,28883300220580992939598538756723087,301056475002715806500065681,309522645683343297752043922,10304702166201142054406405964435862,20771653702081897369456455469699486,102286004640,111950074273,3793203041324257920268678074787,309522645737421677652578724,284130628156466261864092069,3525797111177821447951515521446,37634727005355653271975,301050276302176920407773608,114095002025,284125610047548079492993451,3723878399419406515654096589228,1881880445346907620353327534509,101211345327,3179184781248341435960600039857,309522645665377284733538738,2079960525695456527984223687091,302259054529800367040696758,2535609513438380752900200042936,297430878405763610013012409,2535592586705838537843216519610,309522645665335495506235838,2535609513438380695724521132480,2436495720376259463441191571907,2466273982050450724810612576708,36749283289814641971655,302259202175839138057359817,309522645611292299977789899,37634654943360616010190,114094805455,101209903568,2535609513438380711117683921361,309522645683349892941976018,309521760131528172617109972,696981374102783336584288512231770889916886,302266581756288516842918361,37192960000856571285980,37488324078818037895649,307100217846256132972483043,309522645611314291016176100,37193104116044647141865,3733781915305984538622387294698,36602664210315653419500,101212262893,29856974740725743986936144111047151,3793203039553154298817187156464,2357267558304590876233798455793,37783526084399740719602,308312391481982579375968755,2050233034920795848607724900853,4594126867935236601,3773395991840173693417729036794,70456386216624323759461067773664432638,3729391757939380735]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1147787194721840369197026436207920620521663507186358893366757946494399557181543694468810613892149804043170386272172627940834275555932373085202765932034707365072218953234378684571408671257559093706908134745977307737039769501984607605088097047938220226570346693196061566462910262513423190871874745817840032523956923351139060737653210149569220473853289360882990221745045017101331090464952433340075985995133243415474200878261379890304040102150377497092054740924204916131462119435394671284503515042280369814591874137847783772524395364570266652489266682228466445055481497918883882463820641540571027815202893474935358899530760754141708880172201741898048677100699210218686572374714431102164798302174308864182309387151660511481467467150196293405840935485982417232293044919516144172486375547829604964444408420526962317341563432863062374101490627058162864731275706071002727110952290907796242371443539643317255429570084027582484038163358603518878548381530155849786502878958614353133396166069236861614227064530001594505236870829048108108261983824906706176533403069254118268739233293275506600865573753998239592965163537763657906200889676500108740124665465168498077972428894057665096495073979792401849492399646947733427009526107079305164132155758427953661420946289124555043307055188298534855813495216299369573857600903966829111396383633961835026536282649666154924413028942384875487023029177381130132666116911055478937794708954342244476408317577016449748641136702617791593074008178675540710131760443013898639473284639781085537159476702665440194000457124960326149709844897791493190619601565252564797122371419678358324397489181605195109180190896051740118830015418785519555266731323484945224985023129363490882570472752217215450738442576140952122691323938269536177411080175005149684703186081293400480099916359126404254293427833076448816994817950848815576332512384483646132480158813250637040674434384770628683837566117824893644273632701736775972769029831711806759888190329288169747730474749885940664348440675687541209364132935373572390472743969042221785025785797374677593868023216208662549466520769166731979452027338377588318182194350236769019548430560180403778511232282442276692062305482971375418792444066437407550093040121600817171942959746864988573575545220289460996742724714313637181869604186489428628123910981095935086518381817368686929840800914889455407308087503055459351412671934196050226252258375743699299660140369232784478486332008615599591777347824224127794077777326476731448718153705802535346764582794528820013247655161890158331974946890121604566520774480415844692350354805187574456426248857611911829406562913962857893667786690235461303832030097330000127430450496046602061788906409346890679209095672332921118647480851235957272376047434463078247797611379797544414623705820923336664621586355690291577399422658986492171821251971745341048006666923623366696615531849314541913239461138913839861305403257306430979542300403383218571515466405583403822930563440264672926955184113013318794235991788929105556498499251062759198842955175834450093232625344223510882244369324569733447471695130395030719380957799168828616679248283785805399180474004675303261578781788885659833676952395665387827071886660878314764828300211290590804451585923051808156839241780091734766429834931692055054372619085187634027855794237347641466477407876396024877515695815196395967439418418869460717637859932396118364528915255652289523867473748414727579276297044515286778807858805030136991648129983460826245949401102354679131863522456243426992818512502128525539905531626629216714419461480483704940920275048176235858878994577164222891768164851501390041447401026082078348207268276808726356563458718706650004932991589954273731940211422881366207274333321999163953607971661119071962568670310846815342054087336335309654089519567195805398614662971561104943812039221604067168991385997072756923984301768626143218441010186107170769174591483888171685857278750938882465894915595021055297205951366196488943196340018056700062016882379515481647674635996155161456749434664338573536548497009551729885750579841401251008607118803830415458428034257644420183431729778741942811281189444769053469603396303749189138327585285094033045532286614364901266104057731399377544903512334905151988275886189079875525965729760527128978543196362902184474226160150874506199418941887282675714)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521760131547963826409986,111946928643,86177124868,115170382348,37783526090996810486288,461828554846790351815905810,3367340786149004507199608328723,37783526090985535410708,37635916008439206875672,30992789678531565930457468298039834,30830520495764186554687255288386076,101210690081,479958604479581744309408292,70457359891139638563532955323616924199,250275687007998150288773684,110873776693,115168023094,3733781910583005487027845075511,20771693327045848601883083359392319,696982703574227489305465605738508566008384,308312981777792938081489473,30506011848043778176258150432543300,302259497341767518455140933,3733752895034952956850416652870,3783299521304960605267365433931,2416735828444972180940004954700,295005647204108173386584653,114097164878,4209150892753042071183292895823,31073919316944844212372974356173393,29856974740725743986936139279012435,115168154196,2535602259293131190784249074266,696978715322273227601225813210044405650011,691534197451419366315262964140858274222685,195868859424670205243167326,227305210955793596409877091,303466651661380148934578788,3723877189608053071699988222565,27585315141253940271372237661835879,101209379432,1393964742372168101180394822171437873500779,3723878398533908723922275439213,2535607091896960308367111754350,3723878398533908688737902826097,309522350535497500080345726,22717170333583424735482398665904767,3763492480676610742045980365440,297422908529501671078990465,3773352469772257303688145932931,2436495720376259463445486867076,19797682029174297879332137772880524,3367345621852282965716307153554,25962752021863695313052498836361875,2931643918988356115240303334043,301050571432061101766021788,102821302941,3793203032468739777818262508190,696982703330828645146361929322973008728737,301050276356220114594730669,301049685988345562901713586,3763492480381408725488492253875,2337511298759113074572677255865,218839483087098071665021627,25962752089563983969367094224261821,213351479155282403686396023352931914437,25962752021863695313034906650448582,2050237874164552062214156882631,30506011840789780536712618435154632,113021063881,3763492480381408776077034001104,250275244286140389313188583,36749337333016075899708,2812779912781391136855169569647,295010370093037178250171351,257527470516024240295744472,11419353697741456060291269891690784843111502810,766335835140125821929037571549691443760813251283031006,2060182498991431277513682719711,421290750806430322012477620787980194081537558506447648453290791929,1043083780717407710671057327435504889514855170499389465220741085826219973187505714812435731455]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 260839037097003731946500428543154858511807965456890439446036609629679994656413492452106832488330161218175737783657657985712902674277334749912163319149929494922103375509826041872437105759577337410318599605257330798602370416400188448507688179008968954732584285718810637861709575431014571645395654404709039767441122310270302148994071187940704435978834078216141260244614408794112317786438628462886675505918581415748391901811392164496256972455964125129818419689200993559826939834866156409966523135226253868514088749423935253068293362719432841138734350242341377863759869441995212432070269890294138576430665738249872884486224799303047899337959586661766597563535425659531433544353147763054936707983694796140289517643862648415287269297308159784015824886909720634622201058388098137534736448064445599458975191419673486658888865009936105339753827705456509446055348752064086803307769178549155648184148823971684940776265515114601236613141246836198709482423878563599441035099582398303371221153636420290395013112727231049613710092819006797342524487683618259961302314125092068620161181718942012182930631799421232762304425935123349754201619999287129590132948887824965371984477147525788880090721317074772771055768692110785770580152293959010890412776555059191534841171988601329949768419189125301666682114743937530553237148465463130144349336692671138474483164778060327218780906503293593548983738854764528123490216551777808426061586613234496265553674763136262930848054677840585758531793070297546865293613384182575714269466758719440048943230172203992816739816804719293817097695828350213314371087697421683038626220717304324254855751753285519629657884173695460337200132958761846757362278053130096266835258164452794043807964796727899288532250426399104177814570547473799804475421501869978935716658755074406818778540987631864712855556375756063263488363198551436687489641791817729851714416173046552773063554606781501039339559353770743194395650707574524668183131833568802340034393109622891826640875849950749432234901554121925257361242915372431493748621486920508285914976670607004047477498342909610957745238475816763441453570855406224902101557547896074204489003097179750593830785855776008863027140245980513416067687930554600219680894483548283541061005794138857822236166385297783171572868960403340010786572763092342680320479159473225014982362348879973175335847664013894891449030278474691711806454372005414069736944815037306335197591859296022422478011028920696078998085691844045067613843104124414414146686452937521979726968234221103012468936464320047629938931577629801406180583630530090439675273825749094050558076254803980455342437370615338375586230124565828371236939124654413317979224656607154967716615986303462815295034132490897106176322011843887947516374185763345243518845584245867968741304686221208491061829571368239490144537731771746271763276505984536507745266435523179801592343676589647622561961355899510177217343698189817606601808652792584278378971431112633354239323298488965514022893345958380890446491984864588897310698017384179947184948301065549934049402096902340688879155550745474008604160345775267842680810616724797031796509522777003865139322305382058275235388166815365806703324)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2476177510334501825987165656083,305885979580639835958940695,305885979562621034839184414,309522350517430315079472291,305894981663805400258057380,113020540069,110873253054,295005647186089369313842399,302259497341767517918795017,2476107384224474260752938898709,305885979634683029876970775,25962752021863695240977312612128026,2416716485041508486718147040539,249922448552422044946299815446302037279,4169536812676645655884194387233,309522350535497504375313698,305886274800611405442913571,766323411707186153298314145975285743500813531129746724,1328613907380509462449221802106374469063978,3723878399419406482655862363435,162184314905398927747515689559831188783,2436488466673677744486849549616,3733781910583041515824864040255,766323411707186153298314145961987559485052610207978978,2535607095586705494845100037603,2466273982050450731412783044068,2416686261748444168401519416807,116241765866,2505840914905470024488629048812,1897366483226744043455121086671658007897010612134596817919657222828251251789960703]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 565840182364413661276159463668155515426173860312909531727623863397406958673727088661202141208463330962547765592516532045181587367950626961735511655102485159750441318518727867874511181843601628683783600802659613089724612724406641381882790059410739852365110583562683183789056369862952999652580862110779702547730520061661124588738815725184571372390934265658829118205719207309673618854520066907674654621533016433971028049638234862062319525033237641426816899668736830836059112437137404917888514422282292339019024319400037191928314422574205435081282738070595842301206835941433291068683241097843733652007629930543632848224359157243656951645846930424180794483065476563791296082899070034227007171074240249255772446239026644061624406168074946158701228184520944431537549985149763634978081039798242842281170761131840403502893981491110787652706045767390782605900339172323995529051797928197129133102546754843772705183910947944581644328625487058426907090904043594408795592953074918633085638084975832512279585334143862910932471095853163057851891992188310383922867997934742355229409712159169116890615033386100426646830598027264761222649544066331023990088532539031187419834041470131686399884920689394274238755767548626543834579905341884773380371602360110437539770843324244968024782053937295970354039298857956881185933375202605210894405686671794454931276844794028756951245568436351116001699983931481653959495273421810980446349158233385566475603947179505316867111041286978348955021452415459810370687805308311310771615150650940761200951821821991787116932319598478841522295857125563923631354685117740441917376092484795597381206182117457864955744620854989704779825683008034675622272057574668968592899939521106601173227450326526843624259855835113558378379829294959385289780534619627682541929631433946727800908974094400102570348082167207375806522352794419124478267335151276066622486196293407307991047004544467701399877266260833069260838532710038360798694879497163254620917095888745666995321558169821945823552870080686897497145500449504251865280997528308323244964649725642011438183551401276231812788077737935835978329183689106373824120979033085113067261144504145969760904444574890928535218185288269233356248023750653539561854813687304163705592967036281712440530211154818878420256809858829186327221758329149745015429198709506312114390396582304947943220292112668844532052120941624853172083693021762291913048706267169250791601252427488352234943868442513067091123152416247507755970960151323734759247823185511883801039683082130565260076356202015157083220485665240827230235073446837735283543176257855740955894012731236196235616091243529698200973873420011214719611498947188103924755860650761682689558123934734834099769797468772099634881506509276129255051873322921963165963627681695393601469292904369857467530329789680957075435436386914851357851874168926828220947491409422041422924815092464337599884775547306231802063566626124747343807500)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93545338343162372228798113520306073293239025047074,36749283289818937464357,2535607095586795566837647447590,85080896313544063617944993504364598824,309522350535497500080346665,28272869506508619188043894989909768403445263400490025339841200675617674796,34831632655246777521710,111949289007,2466271563903663596975080740400,276877368242553078756578868,285340734711801393967175240,696981374102783355927101626065837685216842,83086648750900355681845256572353123916,658865096222756303902391921652823510095441,84416120145519756447639098199015986771,3723878399124258614864468776534,32470161148251430590040,2228553225847625515833628431962,99063207515,25962752021863695096846731642181212,2047375332365407684828060050179816663684704,454574999821002989960435300,3783299521304906568672933287527,26043881735241000870702729293338222,85080896283817780883480220993607145071,10304662526724178028491843487176305,85080896402689045516077917554661627511,696981374102783361978372380764608531011193,116241962618,19959772940113096557003625862895231,2436495720228595412469614745216,23909826915584906827394,297423793991242611088889475,302267467254038449236809349,295011108088938300936132230,1897363773436120000793780624871226885608244922777107777924104689408824444650952334,33649779844097590302352,35420667275173707650706,36601258895891119216276,23909718829193849738902,34684040540910610683544,33059484033738884519578,4540129834176255649,23909772878986988361378,32321614270791040505508,37191554706249824999078,102822352552,3793203037191682791817545258665,32026394321216353146539,37486702611429177890477,459410703171527897864083119,25962752021863695313052498836494002,30506011840789780536690616122513075,33060384698677232178869,3773396000105323967916474635958,252571493743627527547370546258772760250,421299188261089483122590093939287779823317204025449063109622666939,421300192842632296295466587961883726810194614532462816249143793341,421300192818097400401649582037540101604337824422980469292643817150,421297380676519947168667383603878504569783410567741349405182039743,51428123617904954418592108239350340785771786143381353489405632,51427657640486404531007424477976251357482694446261664689854145,421297380308646178977618906419507132512910572773617271477386516162,421294166408064674394790143589521612134742094315122570252415571651,421297581396640935996553678177244654061230934701083240853664601796,421299188334685194986829220139336995223833456904077023646499903173,421300192450265541501426808025358536759848542514220689180651853510,421294166064743763950629757010620928288649861788268202855186208455,28272909946428217762590870826485999767460908962595832620404239184943814344,3451282953047354520898887048707429348569162167601023564359766931052233,51428123599955156684303291323702234591558577166722103979710154,421297581396596030627817456110866652653066704656420384609089263309,421299188261089490795652101335292834611248572539815726669527684815,3763492480381408751883483223761,30108185147923100735187,32173968282603196323540,33945143970446965806805,34535439789602838222550,31583672463447323907799,29517817253581004347096,30107896891158669956825,309522645737445879256585946,31436639013189729228507,308303831273912288226481886,360275538129065881879254751,442483380261475680100226784,423138205676134613663028961,308303831273901293110204130,272040779628476411782600419,295005647186089374683272932,297422908529495076428682981,151133585431458815287269094,308303240906033340366493415,297423793973223807016081129,1257898213499540007081870235370,1257898213499503969488221247211,3763491271455481050856539723500,3783298311641415378067088447213,35049271596843900279592537636476654,493257378863210619048629999,115168220912,116242487025,475123491568991181428037363,489630601404366731524511477,109798987510,51427755732175102862546447021028778811718051878610922969667319,51427755732175102862546447021028778811716871286990205558363896,51427755732175102862546447021028778811714805251653950088582905,51427755732175102862546447021028778820180680189865916869023482,51427755732175102862546447021028778811704769844568883101800187,51427755732175102862546447021028778811715985843274667499886332,51427755732175102862546447021028778829852086746782950266672893,51427755732175102862546447021028778811704769844568883101669118,51427755732175102862546447021028778811706836258214107562284799,421296174957978442649980493996267756045402530543966379995296601856,421296174957978442649980493996267756203858855572531090579426023169,421296175203219637748151586383547505250805473851875805098087978754,421296174958002392277489846911153094027531584425948772014800934659,421300192695449857146965771691179672763741464823681985141388777220,421298987491916662904259115219610416891789572285992932508703823621,421299790960938792399396886200656587473090833977785634263827126022,51427755732175102862546447021028778831061012566397579441379079,421296174957978442649980493996267756025590654212121837079943190280,30255578934535570724617,34682797512225863112458,4863953572553266957,4863988756925355792,6277676489913423901881441008219354150355571851745129568019,36602663928806581245716,32470161148247404025622,3451284597949457225024803576772389239368900904807969966890300535117594,1198451700629332496592531134238,2416677798529620899475105158944,272040779628483008852367139,421287737797597336405710968747273975865409016858706092691106469671,291385954105665107338073897,51427657640486404531007424477976251370784125088979558492706605,421291755240790693113760842699937655497431399356991127078321428271,3819512132756707124,2525695107773648276458404779833,2476144861072528324441068771132,421297581494720652073472202443081782002544020896329823706451711806,51427755690266543233671397076803927361769602717137176143763263,26043881732822558899625518589286208,308312981777792936201656129,249913038346299138246847887147439757124,460619628919076135833966405,302267467019820483630143303,302267467019816075650635593,28272707685935706715083358266304448804320307502214092422685928140059875147,99064256332,3723878398533872701730917553997,27156778182317086840655,35569592490168375711569,3451261559479093448039184812248857846971648796387974982908641004132179,2476164203885642158507327035220,2525624985795799388758018594647,51426725805370768604212763410429471972092063724448561947907931,2476109802223759500195002423132,308312391481982578569746269,6277676489913423901881441414006195506165629442992416659295,2337458099824385558176601315168,2436525944407211570107343935329,3733781919438559667073521162082,264782796933714012697237348,308303831273901288814614373,295012731564508993519982438,696981374102476294813105850433238800832363,421299188261113437499979768179607601987232628837092789124244346733,411048357058066173695498096,696981374102783355927101626065837685741425,1897342059106023984279579868544937627303831876149176135614749310782832887280342902,3763492480676610673863373526904,443691420259010822885676921,3723878398533656513547049146235,31583672470044662273916,2416730997464582686614689027965,307092543226093552830650240,244588337076039802588686110220977739650,279289906678997778231400324,421294166408073653860849904657051055574354303157995336301959616389,37191933081186291554183,34535493832798366832520,36306615475246240864138,51427829339857761459229331382786792285545071769007923064117132,37783490024808610928526,32616654085183168976783,304674986644565520563869584,37783526057994817869713,2831228796961461296053546732536721234015194157999775204918080143399865074155984793,2287986436843855914930518726554,696981374021574484514277365536343177828251,83086567542033778560863185592665511838,3451287888958547296611073958619585003610551005325710652614536957171616,3733781917667456045622029195169,3451251684643919689110292555212564709507622044429800962141184559323042,85080896432399607344587011642351163300,28272950379765798892583535272165730973922530059468563544131486016957487013,696982703249649489134464017534816590239654,696982703249649489134168797521465664575400,37045314008291889780650,2238421686427551918456736683947,295012731672674566862411692,29856974723800044570495395249559469,4169536812676645622885960161200,2337507670653596706381431478194,295010370201160965587343283,2228552016921805888008971622325,2297893588806168727225953851318,1350402617231220314772453588674158735267768,307094757591989314265683919,3451279660431228175666262696929556751281650391611009624413903763970007,28272492006362369509965000930183687309072704467882992644224661780184340440,421287737797597336405710903411065685140680768649409461332275533787,36455018197933184128989,256315592694814884812986334,6277841117842580801457419300178339689855641113667323205600,34831632655242214119394,25962752096817538851017280992876518,2436495720228595419067758450663,3179184781248089192591434487784,297428959638095568348846063,696982703574217583366856150860193460918256,82966047815138553649338403485437335629931516528057757180303359]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 48971110732967543090594641369425400583163938411901097390963629696671373156723596296111539262917340925517953728886705007069009230379608955082106563127049713452261164065372227484257297370962455324977056620255510554708761769908895379720332184216421326827377125828904980249783316026086234880725750107802731749203580814906723359508179865995425683185605206455162257255152047265495936947595885691477347339876485114465457466098171369933034750345876761688208528961168388142436124758587878711987602485827033770026301276577329867631197877348587784532557721552671482626872620131164252197721302793170197786743227917411858402415170468871827521135371889971347052610296295623018536853504303519830504412672487722693700425630566413801281045641888567293035865061972767038389482888769887525793417272362073627046466174598787791375495664917917813245626580799667788865651152825522819322396729475283162675949366786804870177750425774870527549568099319462772905928908337514381827613347846431057083222914843961961170840411592227322225657039201513882252686232994456150891483807833952490401352206786126784823952738316874331704528606354515522196059497801670669898232023809412160274146324651328573427286397218993827986972373206703553621953143294544349476612711026360440016903002943253859534428101758233699062524033451528837997042627364580447977318668458817335672873454218366909175703448546626875114774966348522150439067549187265684167364833405723912288005986975926573993119589789883810051458179457326256644315428176346280637116245224322677737738932744185097428348222077143263385527976184352091866936826305859887181905883552282346407979624995070335970576612244950608728980929316298745840988955417236625250236962707225980871711106756267089850766215473761295890471949252168118548979954333434429540547418966147666514928967680783795712395410764534246428692482917954453335613277161255458752907400621258065678345716763160072733750879349351155072526802528871839429891539998575192365967144574030194062934904271799357439318031241364451481361701455390034717888740108521810714139908786293853663608093316211286669220449736724276610959751660080376475371809664813201408558804921446335434568635413191020813637056850944435822077489918871246254158512105299040050288228994715803959713075791618805643451639071789800502561465517518132952071255617368001546128369548680601791477172555875374221460108798732239317238545509753247465597010347380106959960700633771297698693783197898886885088281215908743050254610680108499127102765978703510263538482272374288759478808282970929885807352837530591133467085222988943626703978969010674327859163632074192119612214933574713388883602432335531527975651563182430422612970100492382594002978154503099836286725815206296589940452406165234873713381134258905430943285453860635326435968535585356767655299164510587675124569555245570557724197338860274830868902834585143232256129080545758913480238133369858913580186363166807244695388120146142220994310991972188773472994635675158184309332236279009381440713810685035057305256048703966751366606391879416813270285743426486845641027477681350514598585407386414974727206966131038358016512920967219105987409462216219581958649356758204047127356662269048313044538857982039545679401342733649423314776781324667816603937178617363823473583127791910867307160922744421719661620929897466179689951808095738119455296272698814905210505364788330147718438859011288139898107211503107950842746551226426930285000570400292456200353494985115029559169979480362473936655206172760923562087658547755700976028355108598759628179729916956790890857863898688957107718843324020828197314712119366526061375859437507259853551956068804064764370695819610695090201637498719510676401310612770758067079154826045034849240302470456518425601799250964926181539807284088106455694361520946168387657957771857769)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [691536856150918650112532729344155108448263,302259202175839141010315273,32322082735325394737163,696981374102832883207163850541287111137294,696978715322273238481558189741706977777681,28042438110221288937491,3549179592655149077,227305653569584767202826263,25962752021863400093072132722432024,290167877673881098922629146,28272923426401752303198123932791995265196840737499879011660901047306459166,168822178809387606603971444087015479328,295009779833293012843763745,33208084954392925542435,231610794817167654334379276336714325009729867330810865519300340034744806709289,2812787173567432501524362303531,3451263204983920530364594309208759944134983747509870123279283464869932,231609579934498554818962195931080933560967496455921984221108578699072391518255,285340734711810198651148336,28272923431336056239215402690371106923986811952751128029821728615601969201,259947093583189105867266099,461828554846816746537982005,30506001937269466199600823354562616,301058541308287839143499834,307098446706524521676904508,307090477604956506113710142,28272909954657348149324131011899179791457911883793534410455558429673953349,34093618750726335109191,421299992220591016235295752586015365406504026844702889187444955209,3892234614885201898028365322315,3451282953047575101481183533076134608295076302754013902699737067198542,461828407020607583086942287,25962752060549764298589608973473872,273244834714925284021344337,3451282953047182782622721865528394871456254572993870643876935098079318,2535607095439077382511394199639,3773395991840137655824617052248,308303831273907890179971161,309521760167550372834744411,3423140386208716893,304682366206947704148236383,309521759915285021760067681,3763488853161210035830299433059,11151712112846476762879224931976175824953579623,25962742176372263129399068762052713,421295371660634724751414573110650707390111479103839699201950652522,421299188530856596839076008765911339285222644197772652685393041516,15416493386690639870343116580034672,309521759573011450078992497,17525824341162468728607610947967092,304676020545159103629891703,20365421138231644363140675460995193,23204334450932379557535878146889851,74445774203715787254945616538280204412,51428197189664998895909397048850433835055630883374376862783614,23909772878988867475583,2387033729982806295956517427329,421300393979502268076643108859967381932597400277519316339431217282,28272909954657347854992197888151399466665998968499607600146064045815797893,3763492480381408725489834432647,309522350535433719815772296,3723877189608053051911195859082,3525804365175551058874964514957,3451282950837446875195103367466954685763413054562633247653406075426958,36602664199287515420816,33059303711606328694930,2337458099824385562577063778451,19797493857452180447155474391046295,27009294226942697576605,37634781048553328580767,696941492232277942986023552320022304397475,36749337333015270103220,89733275567097104575281556713905625271,696981374102783336583550101968689448753354,421300192450265540038943916126983849661591096253157176581699836107,421299992220591000889350149202769990197783718061554849309313112270,6277676489913423901881440764810630655800549444633142139093,421287737797597336405710903409071761928233297404824675160112928983,2337458098938887726866921724121,3763492480381156539303864473818,305885979526585640750291163,2387032521352242679496432883934,2416735833167915194939288623327,305891440447455574126205152,2535609513438380717724418382049,309521760131583148199024868,297423351269384836153546982,231611678348552994231629620958691000419051995135269563661312419147542581647591,20771713134087214659384079620970731,2476177510334501924960393042156,37635789863667294771440,309521760131563356989200626,36306507388855183972596,421299188653489174682368959999115091944031434949954073189805889783,2436557382677474330519436204280,13203380631230153812631440553786947424513825017,297423794045288006176938234,421299991901787040558885515386220293746458684533197029558277019903,3451292827079328866165266947764711612696349579279831196895590860364032,2228552017806835285576793921794,388084079850313365321619716,421299188604392429519375227724969363206035075600179061754566711561,2228552017807249618943145875722,272040631477986096472168718,25680714304861597833488,302267762492004611255802129,2387033729982914386746694342933,275657520292902210743572758,2337458099824475636768634411287,305893063778893483495561497,421300192818097401497775810035717290257101448960192734034593224986,4413800345921788191,170161387176995477069626962895728023843,231609579934498554818962192937193848234044067599932722550913440732397712611621,295005647204103770776639782,295010370201167567222085927,3451231931959901285224181753212984617938077112086672475748517966420265,74445774203715786664649797383481399595,2505882018383210803498817296684,36749301299813494135086,284125314881608709078587695,257528356446190115056556336,33797732162838648166709,85080896432399606901774991719746804025,357850307612056555664677179,272040779520321841877621053,3723878398533872664338930374975,658863766021046400477284489219673850255681,3367337155682124784364033808707,22717170344465970757331703403485509,421299991999890700417128431834566352656358351724510968802928662855,24015373314535170207209913720805705,3723878398533602450560311925066,281709381649664939238496588,149555675508627120747522684244203805007,25962752079892577376412470936082768,307104349142302925967628625,2525695103493445145635467237714,2535602259293131190783443769683,308312833285020260097530196,256314707251099346485909845,231611678321579882925320631054829293199717922996877030422803322327446661798230,226094366260204621716724056,15543196623104787459696941991220564873804608756520918469528045680846366087692122233179,475123491568997776618756448,10385831803404314033131170755811693,8337122987065711436386981301919025555720156362678714112369,276871759855834540557343090,3723878398533818590357076351348,25962752021863400093072132722694517,3723878398533872664346716019063,20447125209836485198282560304486779,33797822254624552360317,276871759909884328860096894,20284826335851861729320266833140095,37634654943364911503744,227305210955804590183979393,2386996253282290156061313079683,3882326258719940343936451811717,32616690140372225661319,35422018535405181606281,2297888753102746234897924626826,308303831273912289031690636,51427902914598903722880920654958781456096499951250051364198797,33945143977044304173468,170161873984468820345710939664747960755,37634745028553745439176,6277865080988801888274391897345778113473232384302898911692,766340951867727441928693888108824124806699745528420839,6277865077700423204279860412536962922226830455915072625132,270824768637645866464057839,20771713059125106403549748654742007,70000534793193106895183151714041965902899040259955749069478106084530955399567337299176647151816972796,3451289533458694795335062394978285934996090472607363962741048254306815]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 94103795643217192041892290655791885655613303122889376116441144345596694639354638005721919605204435302237497740502267489365848898559939628518375316799999449943988561626427728486087863841657665038667764692709637393661062237297660610839831685746901730648241859354014396891986369253186118603024766957454354875270299366483492619192043523345934408687759818621383621874826598589981611026462386600442961707455243778504461504714753897054540451631301211512006272519795846257099957937523389503323636755637988866038013011949766322028153939933315984065711510668154066745704436731824080955790891547139227053294816194112049168160678442815587675611525393470684396146996365931514026849097643061030977317992306781915931308180002344053625671179047196849145255235266664047585937216148679474266945719072366635487112836689997094766611672289123090215141987211242821768328639521395563351763979578349377439685074732329643199467600423900749057899244435476550896315044983694055377106408522327512825503519993586298364941008555121948224866303573890901272241190809842959056154760323691885450990412379543044286274962364142826184215917240045391067906149143638616336480652856387268496409893775151041556157390297576588598358653628736883716968490079861686791010949851228860843630363258449496280750912802938741754483483509126093260069461551039531767860853105274020340967984294829692152835537946407897825503796404690167572406255703315824553116381572253221468742158649312414059241828540163668035079548527252700726736230615234019384455436351447565921446661775160205212013932877144216686691937163501537565955957633673101057113641926798115427295275729450409729840819207899286243691171600297151265230789565187000653348971442263796993907769250175632003959234197837624193028710308864054563541937395018493959758537828526636469402815116091570747340216708368530101430032363033217478515536300975218229094685882386297155961301388853161589847869426937643347181090716368643845085167326245765968430046973333966180980899780409351548442284978929033206051414604645758716028143475320481366854107475333765178039651905998808058926367823399763002456617029123098572593597490782999180378944445550696995432072414190259578508344218100111819538285531821853780872471588197332675019022349096020379350965347008737964144795119714047887970410883244896427044067174906191076921004783750438292159249860015723275848580654638253946449682033509356689720626014611507867124720611372937968618885754031298405292386101858262282870432083167809123427803399283669666618100570672592800582798495341684996174113957470475050595281458466679514394316739831968599245638315951962829237995406047855251842290053540897020988398147868355700460437386877447680331915444559724634769318244758491229992626231545563810877980706889545263924910198108442983768410309568195018884583896748892498960050731235211182259437465162619136932198544388780122291194705487742896092255658617259706088130011882889372422220119657722736804543672112120370899499643975082886152277821796044878975674426804166382457284976161498112201963179050874486237837685009623238563493915956457585920100267721055182441628206757531742860538207654208236960231055881244684601036114385900966513979173050888895026882266945130279246802629162797305370687713499535082574294984779288081559473118978073572271421784602574103611695082869267472894863370124646069194290837556704942440880712388044681563212058940482662699692392944032171864405819062658197452036373423054647973721560771877959208690505613321249296033824397747423721268520349691527871948688170551757)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4017553956854798880,766340949726834124133332590176349392925724672611228202,37488324131594596031022,3451291181373659167968197880315367221941436310187076168927351206222384,421295974385000973180476426743833881836964736312898915997840218673,307104349916928658944432690,6277853091925495453545028142968174132886681628825883679283,4594082886394812980,51427731248169063127690308839734264831312223093852689283324470,421297581494687717864647357802506787016450183979909352728239708727,51426725805370768604212756763802685510083810175231511992638010,37783417916627104864827,37783417958408547637820,51428221667698613349473329514919469451469644566708398542723645,31436639006588096059968,309522349994931395518700097,51427927422568455232644617299314083835370941705236948523588164,421287737797597336405710903409071031711969964373274202063101663813,37634745028553745963590,2466253430016441439530350189129,3451278015931227928228013543880902304042294819417013657090931049798218,308303831273890294772243019,295004614078322860752017996,264782501767774642820323917,421298786673733908162385583121283782976776879765313818820283898446,6277859089197464240905152991788902113837893874623164881490,309522645611327484350405204,454574999820965605759785558,2436495720228649453464509323863,1881896165367509749794790808152,3723877189607999037300553325145,51428123608940468750613682464818488943101089076665981105773146,2535609513437822187798076267099,421298182992967729074907622940369273923774245127579907167076915804,3783298311641415384663353432669,19797890003100454939208970683390559,10304672454429650234265696719575648,10304553583165017636569135665093217,10304702164988674459868046803376738,29856964834787577992600490628913763,10304702164991478743359784409111140,10142403264408420234480365308222053,28272802101704232386892764830288358193046977148740438700536906114371852902,20608176124192823071773857920719463,9087618921352024811390322480585320,10304702164991035931339861804751465,84415876746671973370733302711711668842,249923746626636680276808676727407647339,85080734143368688331677951454622816876,84416120135610186781315010644698667629,83086648750910034172654521025814076014,80427868191265308566993721445680716400,80427705813114802182217774076443368049,1361292981876127957943324530677765409249906,1017711554404873293105251045721857102048736365873601139,305890702577699229794441844,309522350517454505678576245,37045548195469024041592,305886274800611405442390650,5709671416650406791040807536877792238129650303,6277859073851607845949878309307103980863095115898162158209,2387032521352242677289356565122,3169350170737839209475057130115,2505820363166608626792581733007,421287737797597336405710974197773616069434815845290686280622840465,2535609513881102575485661977354,37488107697126567353105,37488323869906533653267,37488324114002409986838,1034583358044291839689376188933357995727641,37488252056408372058906,421299187329245390943785224285249774384386629248577552963125287708,461847149182795861154798366,2416730997464690779602815687455,421295170842410073142460498835897396799939511047839211891301718816,290167580598400093340867361,307104350925728376260303651,272038565226472660842093348,10304702164991035156725125017770789,421294366515112613972958598396977935347228611304977861373875460903,3451289536070140663967221075166591145410322860273853308133435983698728,430393531643407235837729578,34536502762275232357163,3451261559479093448039184812248857846971678517829250208566901155470125,296213834703536110908840751,28272909951361517607520794056874535304962565060522793146468847952549813044,2535607095586795531661597350709,1822466577016127052733388954422,51427731209248908971747622637506477171222907901158004068621111,2525695107773648283055474547512,51427240735845486509710117853008523559395450892877810361080634,421299991828203307527619774007979139516338579243149734324764318524,308311653576219420471171902,2535609513438380704520614157119,285340734711847580704873280,36602663981590121454402,231610684200453814833774271104806301812618015300165098934644255384893242907461,309522645611292308568742726,2436525943521749829174854392647,276871169560024181851691848,3733781917667456036819493722953,309522645737445878182714187,305885979580635433348995916,28272909938199691007524067486721788269428616487511954898211640655515392845,295005647258153567937764174,37634727007558166059855,25962752096817538851017276697385808,309522645737434879845342033,421299991901754106350060670745645298760353971859192557197461461843,421287737797597336405710952413720363749515015072002861534939093844,275666374730057602871630677,696978715322085037745663862721507178322774,32322569069099636366167,37488252021223999970140,25680461966938727553886,3179155757435102593695609920352,3451189148037917379835584255977669740328861565453694156240813713955682,37486918810581583502181,35420883269812655266663,163512407106055497606972960848680131432,290175847388020042164214634,231609138074465818393503401921989456457987289568991227492033584936742581869419,20203696714369596246749858442812270,308312981777786339131890543,291385954105731089848114034,3451282953449383172331892664626826332037798917618750246209801620986741,2535609513438380717723344640886,28272990846016885152118827591536110790030347819708842514910857843639753594,85080896283817784868445319669868370812,3496097430124663032834954894205,3793203037191682791815397776254,20771713132869729046109493878725508,421299992245063043442235635311153332968674273131924589693117569926,276871759909884336914471828,152211859741562280644666207204574337946,301050276284162521898818459,25962752021863695240961919449340828,301050276356224514788039582,85080734143368688331677918469273983910,51426725805370768604212756763802616164887066977079248829127591,14318102107125934558265176444415200250598628264,301055737187011454325857193,6277676489913423901881441089329075497473848855746180389818,2238421687165529787589800860608,2416716485631804297076852038593,8544730459006675044936752794432916920858761676365704007364625907329463305446673208629226887289848,15543159520780259327105045964232046224369075878819710268400441559095629421589121309689,68084454032731740110139791730360849024602018043140528454649039927352027525443871017288236801640995839]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 72064679380079253480711931697015834816489966790853746219159542148585700290880462000876931348981778329818111398015598473263591482347544894708196508397984540797627842054645513478656910652416613922407930829608065846037016264199637411513596562062853064617197774444902580609457150476790217252503447811323307358001991836879114094491213486792570421720557569429835331448969721529458287379290960821660687687676424907639073579565915728772866140147786000701817699752551984340592812750842858788452713825738899042690629894639046241279996571957399662428511240040787532550448131296400194178137188740373199781212760667413958320276816228883629066965309467319133618492064668162462587017549428933319404825919043737361907971469931303734133382482242146323257269465066858848037384771866360279181594366270860701466640263263508408648013763015353159137458135894995130561748295891208799882221312851049356945180134746358199477972597912708215714552015990717932709051419049025941785365792791015826324084770319759216750860004399423642109780878717685424508563234801484349459931854425009380923744691295086863798626915774530488153630012552841653590022838624096489452741350357475639150288909666169012045806589554390150974276733779620212812733647332110990348087199610930072874411112711205928712004850330627782059149401802868127161706446681741175891033852980821686571060496447079780941191713942052197229456354714077213127909767345730199207793462899580740767384426890472818272903112391238083883206592660714302284385218804120654799619883900117135842588323140114514930274588225432876207254521693889559963019148421965764130375625250978643857572022094746887795746099874482662242636634994337189529902488775222314716561512486977826404954279233335440931468830341662390940597747642928306344885773374459691594946787285968261416713376619686234034167947944408497187922667039932328930403311519354131125379189876992749016900775416482854669528770756194620158026308966962810626464903611353953966055710852979669767540519961433426189975682783582014341866872116369476231538634687398472617019221734928226345993048284656572450465313569315577552771558877718825043613073608337270404220658982020978867009913729713886250584867637306111115655654639062684172188257571754689581044568556782845792284411398778421607639363127905042723173305788003261365579670261029914803075923461149572995384713030420935598499865666451345008205318986318194102536289985304262047504366936929304894436830036530359287866329712580310600457964759473383357177124696028788662938780346211539135946810175296169950915367144706434164209312877723855827959792266059399902719595411451222502044163567728025067503255878250109222223723660271710519942376669549828489326672286103774290156766980204850590016159679823342067158680307766431743040208721687596238713779369680336624457870089664795078577821082491280824526885595950084193358312610320679422014732908185613656760169958053189611549272345065083526452569091996139554328467647146948920326346696369864792691860757015709060899631934696505490501328235903717210298701314230942183213061201912130549180498834165224502157120705936779861449780707795834214859178463082475782625336203503477516774457280627498461492083592198369901203009212010743522382517487500834462806969468925171171898927614882571900069601996191614404499348486126145704637208918829043697597949963341113585327659878992180323359956029126908930725258859561506356274002133922265626228215716525326928333723879643591559563672026755052234311226457595185777)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421300393709887813321699757338045838138636965412581597260156935599,296214573077765996479421874,127329684566797087753536901876238421969048866192777245864921931819119255322117368745729462,227305210955813391914638775,3723878398533368230394339827128,3763488853161210035821708484025,51428123599943099117383902609892835605691913950999576277065147,2535602259293131190792571592125,421299188530832643557812562523768705902820234786479583889753808320,93544669299027679888627522393535075835317221432769,421299188334649269084241967568459130002027580347303860784310689221,421299991999890700417128431834566352656377695865790376176811679175,28272909954657347855090973476355026365008244964008977050906157670118366666,186101736938003322226029713788517260747,421296777829506159138675812951592196959909351950006383972289781196,305885979634683029877071309,20284846164652564932834603175615952,10973219025011673613057445697631738572217097682,28272882986481550979803890436704812555015237069056202656812719391183379923,10304583293725960377582953639681494,302259202175839142352952791,2060145020667439529546261634520,421287737797597336405710963304749947213219593227035071233771085274,3451289529842348505103441151231894048806293440363579220664512800529885,307093872184388361979370975,36601078573765005450721,301049538324314381729177059,29856974723800339592247008747101669,3451291176752682363919266579798544589459891726255176415604956044631528,3723878398533872686337485446634,3451292827882920598686240973291461558095466264641646177713246794849773,28272990841080372240272997734552076988098421672278786850074300864730668526,34683914569881133915631,1812555803146926324958976581104,3783299521305122741461758975474,1897368297558592131812213321702056325019054793716247992127057080545437336212512254,28272963879487195730218548457194176746889660257177406605861491449457974783]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3319825611461120910084575952919900824814671839445846805080992469149730139548034366070840063635329924703042145160246959204841589849156616117435984465741385236277469759848993636218237881419569047678999945862828226151210674635334445992109815192266167136416641968734552071642261447202176604335995414795562212984990191817959910579057910350693241135059742726502903820782082208140244362136003374589149947048966301034827917464781907580686828948871317222443619600575127751623990777129502194572132019759978189180669604096560200060305780932774666891782080072162626150953664267505598114790163686840734232219525344646823001621185315390256762191868869659225579456560968684651273122587463488790432491378771003480213432788032353977665387971496202214081693109333496372574597525564897965892306090417147013025116646243274132731751971540796048223189051610362798002377411579553201698628928838062128115165266556546883438139092868921976759943911372954000761539089545580684514834892458169761583049778468805161555012320723608049630560020467440450462272900825850119420179320928877852650622127800843130628929648724720556090781099813207135686643338959216773770195763312834809863661741890206091063968857101891780724048374295448560251672719818583523799567041248162780634972066106710887927434207116570339145341200139631355393762904787418895240955966227028227604254881147007977139699630282337916668353844402289116068804846017859132169198258582529320422001867433127661011155314921697138420598618533479073234829361401156459930433910836307552345296073498249864383261961048955221297193784882135682608733156178171896519457215452753360462074027614391817643245690889549221134704643749783272574162830413003212223741795973203169430077897850198950967836700373938896114714703793736613816459406911291145674782194019728717407160363479185128343550997789430406252160228914371492070588612260953848216545989468489735731586683458016895900892279227762925201004844010684927640014087767122342433985146264837629368737421303776620969989917262099903507745554075882030434298820707743542628215460687322448232809760840089005077182935067783502751733861458303393490796817821982073030199240320653487396401482230703299544392476745446374291560443193049644475889689641593205215322659731543195789822040493040472773975506875793006034324395279792587791822405497508585165138454501830586485738790017098868532907941945810752363348658688044252167898710486112546348009417056381721226413022720572068781498063055052872380246737672346166259229719212648402743043561934750720484865258274192012922977416407981536926099137621683070250344132985783412355930191990949406691609453489343412581863047787491599203320816853491235185092531945102267054392985753327901573588668107406279954351869789807164233338775902164301608821351932956427020590843380941582415882310864290651790298391104849476755574286590252854278556554134242036137544595396202878166565869212665638991722870523541424335309494340223148275794070956455613042594391524232)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3451289536069748407966483372201479633043609441656926179947583107931648,2535592586705838537842411216385,307088411101245885639859715,421299992196062092769436166401506994175210127690024776046207737348,270822702007711306288635397,3723878398533530359980925165062,3525783811222792113366019251719,28272977346294886129588930571108151991208641743577591641211981340747931149,30107896902154591837710,2436495720228649482054496198159,284124281611710407660215825,2456268905473147156973986553362,1350402613011954167762217370892359016160788,646734717753039345335507101497812351672046523075683009034082754073,28272141500726619175613099645981372078283645153089124782403670560922836506,646734717753039345335507101497810810050445812082201164998712925723,231605383173952464286622512297686746108766772436301856841844869128213915442716,169105443153488546997098240177116209418520420880963518321704159928390049682299013430386205,10304662526724178028491843218742814,165508845783010271029999256279255359008,1897311298961018587436011620805509374920028867035854846824729122420412326911090210,56377825827973983313443,2436488466673677687309020143140,270825063749467273217154597,3723877189607782855722345995814,290168910709783553533025832,299840317266700586930937386,295005647258153567938289195,1198462580961709028253224443437,231605383173952464286622512296224530782241342436627341012389212652867848183343,168167463479201759603595612011378286132,309522350283161771670412854,227304768017763045266857527,19959772942531243344146863953223227,308312980876996044913450556,696978715322273227601225777172449145658948,25962752096824622490822376517246535,2337478651710892959462247145048,84415795567515961177601501204367515226,12750215678570291267557607189359232391594674335647283267763009517701385455421257674029878038699611,297423351251339651318586972,19878583880573357099700322149080675,445983161759852208192600861225814048442548410730463245910393396836,127329927370761313358431479835522773725489103313334516137320818136543980151152396290924135,2416686261453242209030447603304,1257883702847407272653900193385,85080896283817785163665322033730821738,2466273990020326920764349259371,19960198792695831695346800077250156,2466271563903627561578576092782,31732093114755835895407,411052931922660649335398000,309522645683327902709423731,84415876746691316183847136778507492982,3451292827882920487938031356649807174701419080769909578762683702746744,27156904261108635737722,307089591692866598755802749,299847252377682208361979521,3451292815628522169847741487159862825331319743939845607744251871796866,25962752079892577376412467714367107,257528946742000473761554053,1897311298961018587436011620799521237871730829420254230171875795324222556772441734,2337507670653596743769121791623,10142403264407387216812237573332616,2456330566888990515666221801101,309521760167576760308506256,696981374102753636903678039636835883818641,696981374102595161235836397127579852611218,252580904543996712395385896879654739607,229723505226832825865707160,696981372966730681650517068007222308413081,297428959638095574791593632,37635645818847963881121,2337458098201018016699395514018,37193103907133142900389,3763492480381408787072150281894,696967412583883564673603673563082477543079,355559865055425015927177773060713189361200953218059043781352597093827629457070,51428270572848948387022934662291927919770202692902319584878260,6277865077700423204279860331387490870623551153885837958846,304671740017608549830270655,51428270716521866889460616499502800262522402161694791959486149,1604554069186609381551642025670,14686178061553374460690849158438600,3451189148037917379835584300639052492667672540801132445650571125235403,421287737797597336405710974199103330872761989522101314481040563917,1881896165367383631412501225166,3644649027684030510063299108559,231605383173952464286622512297686478527049638527547724515226671665765256437457,1339504276001264583296413718627334721576659,85080734143402544896157597950016790228,3525793483219698919139366248150,3451210540400656109545633738673505057454930771048005998915936072933079,28272734691963934196767590271768380725896982872880027355086103656532975325,36749301304219057397470,15416453767772203485967539201744610,1897311298961018587436011620799522333998002385734250756736197453841949155473432291,421300191665523052812707438009562672061639784700257646044657917669,152213888160804147866890674720773185319,127330170322949368707733166485683069106336101233126889059414479838426536798695220713529240,307103759260823717947416498,307103758792315214134288309,231611678321579882924486875656732009590447774964806767044416445319885104259003,307089591692866605198647228,28272788618431854001281335616308723712358947715794047288344729787479007169,28272788618431854001281335616308718265182620989208800128543396758626934722,10526975427363818428174855504446067778798165963,11419266572827777170833007876254124809094307790,127330170293302975360191554326141910407717236045927391827524553462696779450154612729749480,20122260003954167528436735651094506,30506011848044368562140501685608428,6081511072910203566449698961017294216176374167019942354930,41524249444055601582161214038651335495977351783372996697036423157935022068,844453768102152902603843981890294064680801472425564819154434010522248554927363068256721762961340593250303]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 403470906398172544472025125234961487541527381599349157314636594619309137585222818585857134732069519153124832520048447203296237977178655327436050435673534942638806601492183082818450748203199756520023588191412039341760333118238461475636077723013104156764896148541370174089169269418586856053210627881263488818112977550080643635678958105039016487459125980208308743047025512823405506654052093755210977741440705614222687761480452604997992347191550447959673596668113206960046482777943407371396277989791382770825497081446604881718303093257395071040730585953978250043420154631571081037467632879519642163167780245085411496068069727890974174630572385526997752208771416907138907996293214372076719355005684692448876191085888369125356020586250453859597752632693093335754917552915822287719752860559967568259445751752981549609446667456764302178441217299093819635393481046106488873455046728880166385918403270157852147840564100529595887327510616952978482510674416084297127811863611531852198161812602566393441962603466015811302412258094796481578306940011535416550378033891531372513787157889933178408401604026669086949746704066132178336845723923075129910968953825220848792424443031304649291381180233533714455722499488160297594780969489116603561606466499056108200260029560675795917608308333869890119689578461089589007717694479879652620868998388460913036296740082672866799457148927071953314386440203782716000597015142931938834912529718776061242092158723765817017651397327838750666375021567997896354867316444262829971807024669788400467503987370188777638548739636016230566708697396008855724357502847774544875387003068816334174373165335440117152197539535574024212864085239786432714213626592467827313338027071708890540093810904502765385869808979978298735209856652835490426625879834028020364141653960527882073072033645797074999943364980102082604015370524715588207860822892848017503272011109828591537696447625902697061270326806030559799239920683103403723882240851542141141127849607688596062987566486740286835500488266486374323182512556079947457372921291076311202144540745401772531608867710477740461356002842144664498079038740156446447118594655764963687929713068710309665738394163170893497224774875142466715641288942127210105160380692666815709185908993623728314345470686920681601234680955403627029500709653274826016348237291025186155547357141428617556971466060198140994419458893649344135559818979111282125854749437534669869564907620737856431099788042801303209446023899924986051528786169385737019830059224377112090159056609179431834809005902709391349544723021708356323735112720651084957244152926668146004427236520921121900448146036358756548082769795051365985681027250183038554578509640427727378089010370555231566007227975099598244398819467564977796636059451579187706832665172314476975865074589000619256741312435176422704879371874836138298856382227980240327815734053116584967573559408681490150252820232484931872686364332896978716597730662907507085969145578996254852046778917506189912558255988075650344941127549898309429544438749728159194865194440388001945110725170145548252273012863878409325091853472871425179683114378630213040634460091404733086350626645489394783225399912900260662590371990733380651675961260151791094525264235143006736943413237221120278936911806967039234446817208305172264119621378597271117090514065863994524292)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28558900523671824005078462306885652,28272141500726619175613106225459741358302995907579743722919731218015494174,421299789931011988065138552517710845582781563341374645251844513840,10304672454430092307594128318242865,301050276284162521898295359,85080896432389933723555995882995458120,31436548934595548848342,15542774161088664268275807197663300631274083323433873873537150371278629342499983761669,51427902905619437663119853125515361641256879087651366808494420,279288873571240062810694001,1897351107571797120100332102765415310021850360509435465612859464880635482045587836,2069085621009909248112654954242737271906689,4107749086650343811,304685907117057158765912507,51427804694204525156809993724795614801016290065311244458303941,421287737797597336405710919746613139250281168648084156438409028038,210375525024782773476139479,309521760167611957566513624,57422600641804493534918046737040055794402066981897912654492943392623393639649763923549086593492859632820064297438,51428123599955156684303291323783384067240204531824993619583457,6277847101230194831193172384720954369072598094498770100721,696982703574168036743981425088602657792500,1339503611224888571765492506825836255486454,51428123584977322351115456727487271285779320186084961247207927,124962604668634621469524511551470215677,252573441607617021993314591299783795199]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 181728933814968793158031709516429676135920606899321218415418966065863519011750709428367429513263203278032457639157260358421952395370325549615204283604297825109584366410072341868958604575633362667362073359901364243694855765525540418103465410640116386663678545320638116489370806734513852310852636942983842197147873909596730492989819876129555108050076817808229852654267094345207188369685333477219167062197192628203288887345982887438749588675017321228974170371579021837219077925115244717392995716326634758366527021898885044420487156917548903746094628023903298093301485784556460329274197569796145365099761375769125968242088287530847250341418793792454402493109814857508212253075691779512529830795311878661400507293305771759914421140918248789586840867227873439001794266470317226735031962162201770416972955828581435191395517309958937370303259888877279122845077188665360872245474719422381458498730400930627645262018278582400496957468807168304922691173732344088978560527305428077648046750022410430170750049746337652486851440822426839067134875087776460844398428911106848943535226038553260120827734171548201961858408158993288191735562284076029191213271027101896947591791317049696959069312413032829568986509519303442612297585442161815708936684359070548354784588358135379486206223012636804672040208035015377430429316910006193606709874373544556973388053918644077792315110856418953041819660281054829320532652364490026536857653406537645075486813837380981981487365661475203924737370823728320512481621466697354592448570119406795874299097549914849587920346056458311308407624928043376488983406844396744176025469146480401339524822484451545749367590426346596128571938591282169731723739537113885042773146872463884056931519028691050929881605908701859760389604722463932196930719203995114363747593493607692063596384373540130569472313759248591823657207958527589678743493486309592241413475957800594970759972723731487703601072906432528925372959116534092745519550066593892346137278083092134646124965339850252049548047735677927381739367418168725110207384226324761294923215273135395879868946176637785157900173778687208797408966362705585663851723279410483585945717559623656942110061217122816953463920269710614243143079166771866170933477043043371626393949595489855573293275532551344703021995959432663452239454294900754619927750168815558827107893323491700074413055655944872479512929274637178588308524782091733856454749364199728136045974333620475772265068939444353124963739698774972105025947558808287810290312130814653028037201646754436278589232213490305144256880109004924063651301332077526727872313922718380165461789530073181921341422060058438273523209307735097262442924267786735340607783209414414414099853179360854666526581734172686967979593773435780544948604372393238611016051261312763249664108332704149021020899520804345144365661634837384650282034649112403629815778704202358161160510805729489648057984791278703442193162816270732766097548646235462601400709393926488013179386580729809)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [10304702164983951516895837552583222,15254224201504966097470271701951158,272039745962226158515561152,231610794790196187728864184732241216112821418099753562204393897255899428201177,287123632921345231827787419304745280369,257528946778035870267384754,696982703574217560394166525173456816284600,257528799204034895367742395,297423793973223808626893756,421296576054923470084587468594856040290468753137483978935259538367,15542774161088664268275807197663300631274127973924931771398572181145916141230990730192,51427804694204525156809993724795614801025144646581813118936017,80426732188102589219900705862163669971,15543218846138559611529767152518754444344955328639021766903980815897591472815652774911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 968515974860148874202302907950042963938589653383543217332891095002415196717079174815023875749396152721674851378436699110812261018060446915332976456820993223126373362542319638855453843309081931026277445696633074693781110334849508740271845631379598700395193517076621907557799964141302815965307836257926944610909762058142460850167101981083035704150545814933570928297686897021883433659801509979259473639687097630170837381811564192877941869116786727117232348524336171235505600120426426126984880581138042815110294994136994681025103103343682053236219977737354943980185554398983735089237145842439652976355915598247560578891394272989380757600111413887735616085876096317991172389339655420112214993672777878238961534663347561259480135332158071880272664705932393953938281741235441563688107044303222293226297586558637545960970270892300116068866317286482134688657867213676051720988170181200521013534396624084980544483042102108637689614895662227501479788083684721190555010078818539792718192426303187010876922344103777638089337808213776499320240886357741042266096909083440400994451209216954082047810649211418279470691154581791879365995838018427906221920010880831064544494540013302419805581371239177716143130052091002574554085759511727766977568919208663107391361747244127039872790081115958448516367152082861861221948354948543956843626560125942007239907080123933880359206539011962934054295015951234995403737400305156176506738560477748396559460598976176895755086616363284965202190931432693059946191986322701297580198947049266668535900612364300741679748597207978551524696998749970666015650637089460800924469438974523392252414695707082554112111560522488614000886943272893359635452370699957194314247967243781576611549929984281876428482755314122366534061890140727243465661798960287202670497491459751860313022347474158164659150808441397453323901974542682795058951118893384767994577122884304620440492795998486265668224598763648400973217681286033776455772262643451250206881861742033215408026781166823261898347517773157477276869172455796572692051336074041782040044346292602911896334797249677513050972966995042576386561970944333190178815585109104981384795691174284435672266651287406120906050511472925953875613263620650857102558383191542588022176523136254317917971749795703563972663199634591158685084330941331310703721196221484584907876325980868284483352038063540161019097650094922025868314970191191369386039713840874192878963536772588033935704588614939130345293622251017860128662760263671131390760002628976225707355939600092591756089479088086711197335370991483860784911761859225981600088259412497920006645470488472602761566291408912017358787294314561524864012317223691548044510546373156940697534129327656034116455294989215575174199486865739177776978473408798466777058987161181539204750974613551598838502545241637014634196444241652105456575536024422297920964640488794810348236651081331441211875335357939892901189553010238872078293914553283935531789566828875005)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [10304702164988673883365509836874768,2456330566888990515668637721618,37783526016212301489172,766338757474389017479635290963315268220489740472722453,3451279661435736203584591277349915429652823166029738287326296468792342,696967412583883564672570601847360093463575,20609027887392046307192482953077785,2535607088944868703243995620379,2535607094257530996472346485788,2535607092486643565396229530653,2535607093372087280934288008222,37340155633507915408416,305885979562621037255631905,309522350517430324744299554,305885979580635435764917283,27747164064665387050020,34831578539479455081509,309522645052762382226629670,259946208121448173377922087,285340291827831633759872040,6277856098234363443212330887947875031018722824027506648105,1257880076069948437562737533994,51428270716539039712110662708830556856433391297094169161278508,3169280050826692272139925955629,3723877190198438989235613901870,10304672454427731124352693495112752,9817855003816565987181850761929777,20203696703488673520364641367893042,10304702155317857712344025053406259,28272141500726619175613099645535221042754070121658610963426417560164541492,35049241881443711800614141754647605,9817716331555491848114816317957174,84415795567515961472821514555293180983,83086648671663730686843616574586758200,680645826567266807663659079811692598666297,15543174385595347060002001171277139427423312891247973213439607537662428913592743928890,7009594804907775089711675627080084935840096067126210040831658128982347856402559072698863109557233841896989755,6277847119135150962439366616662870433538622337119683519548,276871759963927531099923518,51428221610815141409435986485036420766840547438608288144335936,28272990846016885348278256822369879214050613750099305981211501780469195842,231605383173952464286622512305360655707830478067442431456626886473178602710084,3451282953047575200256771736703032950541071812123464662793361369769032,12750215678570291267557607189359232391594674251837471741234245364724151790009993115846675464922189,3525783811222792113367361430606,4468072241212073041,29856974733472189105285962174604376,301058835699517911549027417,2476177510334555939558418130010,309522645665335493895431259,37488252056408374027359,421297581494687717864647357802506787016450187374110262290797208678,5709671415985387303434368606771769558005458030,421296174614663522901031526788428789301516068176463925100686517377,257527913382008192785130797,16876708002055585573992883529360690,309522350427358332196889932,3654553748068741149434301130061,421299992196014202283784107374683295959361071391175082925672539471,170161711121076042444930517951235761492,696982703249649508479343382827343434720600,80427868191265308566957683848541906270,766317930897634753647636831921340239813479808006792651,3723878398533872721526152504781,51427829291961064425211648221686082044692900446260815079581134,231610684375726378261399853890984999261896761688906192398470648109333681710543,3451282953449015472177673054927718670997149603390760613327600326976976,276871759909884330202277329,295005647204103772118820306,207957674394377424649627091,290167877674017455007475158,307098446130153936842040791,252573928226992393530623672071119349209,51428123453277025261692532260814973076740387382858933483775450,1897367389730012782310890794208998638574271431290955673552172268964705849763079646,301050276302181319259104738,165507384894864844945265952432606914021,290164629966060217620014566,1881894954818214494106166961639,51427633054703948177257857589847503749106957417361917912983017,766317930897634753647636693268415633018244283151328750,3451292827882920487938031356644361326629102905275622192916761966192111,15543241093599986743805645706134752266849451661892619673955883114902091065734556722681,295005647258153567938291194,51428221532991640678584913042934926052727610074764682252428795,6277859073851518637522572392936372997163375790924191671804,221259253295808386007868926,22432411854889262753279]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 448061629442718926539860388964521414937515205219886851245895119159764300079436447863146947834105809151511872668023030759621930713385563370577664040359876264299261523126663429953025145782025329844432946695576364562937953224649847711511019585868586961923939313853413789267292309279331131219295141657227987174972200286633711651085560093743863366658870222831759079450976989920273140955406985895094648981716410470304620506110107673929899259389079443652525806255346458802748107080162167385409823345093066240343775631142550872514632855993735221507063930124984688721062103728136930056083595581072393032509735010970994527928636020416594464337516376056959409411223623722961021543016618801110310059075676063818431162387642648342976690065949500563770160620161419882802824608732410174002357257461216559078447510876405710848541718848657548058193600926965876273935645153028302468442274471843179933087264565025692533609584140642103979059891238478627799286809611053702651459834526948533924114149475256477432613377872498701645070990345848083342090922079465682036199627265750678333055410461395864691224964916230798698948656319004358338739951552673445901201818297729961996268618374987715408586150905262229949796874787663589197610369587596647695834467644184312589154250974358632273438493638464358532815555981888511593978055998944012288636109184466573806067928244005389369449109807199765442339837554461553380238786043231022553897136514936228291933615788737790356083901736215552975867075854605195109683540810024814392014327966139271888766214657579254172951472527284942844060678769306142901147187441095334628516413906791997554424967438847240946127534614756038479555854358689980159227384305508126900108611958082946647234480573057896614713364146289268617212551930082280357314462152712944507247964021732073450719755288520361117780921932329937577899703337244627811433898942693501592767165417345064872197821753422719578689384251058346308720399675427587876284768575289587434120428139899519759729917479219566092764335343637642779609122509156295377918112320783588261127228664680674861877192172805103422602410467101695408726746141943122039947049048834824178574114596602237390396675925486929837062369068230562275319422987041682290518339036876924769553930435546093802774112538860423003954582950411725664352615859462800277980414472942588148593431851941512659886871867176418409643063172121604686200292467959195440637392248745228179753555983934171530160177027293869673218085694990601926995875433564077090784347621153518058462269586442906233976849509220379253573713595494874040585976631595208526205764650632941506797117644508964183407405928017766255580206869947708248089882745046174761869127683807227774819919348384428730638661401510909915413671882879518234443346485581192032529301431472079302962943057712386469365642573597424685765482865570054619445697729866926247943840265148967354206709408005611420563289630729703298399795874431353732239045609788211304131717256060796168963161325329439157784881873303776115654772819390024596070243944997777180550181062711110617372057057108417323483387180385661914675341209797470187581482739321985274694568514505200789604094829962168294957767378521935308298429053110579896890668405463616272169975906591978164407557429700437666393224916314255212436880)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309522350157131355680286208,309522350517465499452089861,36599511303498198394376,231612230191615749061881250979998540493245372170996038820036549414754418861578,28272977366043351396236103144544058306921882182135131077058767732368909839,290168910637725959495099921,305885979634685230510122514,23041778053987071111786897221494292,3723878398533872699523302991381,302259497341767516307957270,51428123599943099117383902609892835605691913950999576277067288,421300193136730745030927582977618899286909161225469003319772882458,766340218976026348382553494648147984503509396405265950,309522645232906367321220646,421296175129668834541027366244407857345513066569941066597341767207,51426725805370768604212765405082761935675961568134431308162607,207956492793932798521288365,3723878398533818643129607956142,23319422840687685445296,766340949726834124133332590199322967995122548193797809,421300393562705389520750214436441215409066784231126880501432755890,2476164204180808097878546818743,3723878398533656460770491016897,187009079664240866114692001110402299172415013905855673221262673220955167546137759659009736,127330109599714246042065329355521074594633306971627198821237468642838344786580507083056847,11151712103540825691087999020226725076443998039,6277865078067448890536013748527227136970549056110819452822,309522645521136743473457047,3179143669062061910571241383833,1897363773657002858649295750354399126793006125102797095506123797550488367349540780,170161873905282970235151148285258770354,19472975300166533287449279930705845,170156437684668315450845627099655382968,696982703249649497591336151901919766652857,301050276248127125394171840,231607150074938782313328833231829752893190296575666963827000059156330173081539,309522645665370679878854596,4288337944261762636881930430405,37783526022810445785031,25962752096822261307552350365067209,15543218857900018459507388146343952609239947341438558225227076064489792248996432881620,297422908529501675373438933,421299991828215283072036063426490900509857856466212795036021467099,421300393734407754033031690032522507096551589565282616972598487030,309522350535468904187865079,10714353034958173845274852125666378031962212550803329402522007051296658892857039791336572374427647]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6700387278560310338109951487008779712591583744450895365596826240664448478047973135299940966126904791192633499000932183264692238645441902905185131759494043423137862177474146177534143855851556096156456273332629286682226818531694127978742891424301767262689544274649644090877972761926530426633464494949438801690461656011056045404983645581462286080880098956083502809828435389348582339677805287963676727756574932275217481945992435070397679111379843359631271299803115370914805925059366366445057214921491728877635462215686471094379100430437018965724782295696683276301255382368096086766854116979093007289775277388087231833120043113886975237912208433770311756956021436914009052848243460944016340805230429332207255080456437867641739202309641835915549048413180382576717403183651917245268056028646785241404060832663150985478261784701118450459324579351270405274176085568337002272559438143016750434209564123079995150293669500409139949476472975344013832982993527358501491027876652838312315386294178765468520787502564606558160902964911200692155765981786319867177979640072046880046721821065900543740226494692451666643622385847832426637452504879519138140324611806638275185012262802657491605997001003086642549525936355217905128244481786424999426695293567439807230844958221097011867548795102134754664842659701635132433502212465794712979476007520184364621166914674753107043472460902417979408538747252636010615864241993525243807365309549937738873097037903601388874536661788935429617672572047187673355177057953676438539695292473975615481957148765015890564172227729222033681136177645400531638995635520238955373744813030991254679098640964646917102387396311607401825874770786866560018273375244845943713109954628292261647948423361687609468828149371836368708613179034373517161341353356216286797075628980095624065326534155584491161587290632337177033288124502563639991898969572223244989162383352390551800354678452894348639562353915075568681613302046089784392295869828162458427942254053873726853630424610284169115524462742061943760391423305426950362686141388740315715626862207866470519345237506787878533374798268964263152060436451146824242425978481422475847147907240142433335544332627506983254825871074137727649998113553112037841463587289529201301637681180091609579196082818357473157601722293280844016603843919099848636899898877642430501303555292631936584972354158593421759374839502047271426094964085164676680786564258684910164921928022790974778299603441452826035870573868416929914220243219543098238025561917539527578821684835800013968205256010070333371113985128951846895131165575992940293491615210570148898810614981974168964911639629115817097693460623661880880388004149631648832815961401818570400259589643019333426219842042014501589190036414118237896161145941240432229088684657460894592581979427342592250860435005928977317911188888341612538171523123611608956348194336276272114830761317319406839621045440331760722403142065079754813481387863266860188522770179554629520776669691978256972428150470129823384662841638545816555924664295201688574719334058506077265689799531728032155636597735882139217676366632298000490213563962)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1897311298961018587436011620799526718592117349266214011092427451216312342814074884,28272141500726619175613099646561245903274499331243526674538573664182544404,3451243450491802533666476838068051886346469385763552515122879907244110,6277865072219792064288974388123688463973144820355362105425,37783417923224175552598,6277676489913423901881441089487641837851069527360160049312,6277847113287672542153915501244464046287399288256274016452,3451274715078391636581643247127501104137311973637857981300749926049989,421298183507898203792768513355244055051832976707134517006906075337,51428221664703995334921780375506239543677650385540214166563018,84415795567535306352132763886609213644,127326405927638337685715412563257758771397289069119619942381368651557800958355904806463709,51427927392623382631551005917775174227619579012299517055641827,3773396000990821726650061564146,51427633117561672141845931662148549239738466566315696955762934,28272748166998946270241291736932222173545307314229093950570527955832711417,11419206683131199065845503930205133527084607743,51427534974989332760370922655637676989164746948315341264955758,5122811161125847763504654564403349123326267272626772586362914751818105,421294366515112613972958598394983849885334086686316233443238521343]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 66892649829484527140452113701899036442854817316359942997122223014412929807606859288876148423924965683972151531697683874734446095366974519289481047577741410707129970111752216706735202263482701813332896605340359445086273848597837845567623911258573276850433208471747408867913158615199767538747991173499212741211231176146745702968606486643752818576494057829722280634355444402144854246822803502997276951655681422730699003155063869374220716705516472586790536004333489887582566049352889393638670923623867952825991154716653495006665146833001325749061549456094052193451606913635813341595545176917158046420184005739729085055216038615872825021708979193073135595743491365682774568704602858823199345923723224859673646026645574757408385447315965151183017642539861020367176398665070496207295522905639890551775141313752193708522818480722682296238091021226958660497234391971242814203688999209695145459309868278697804106475781377108744106273025804088953586564921263126880139021942450322938628479430473343884868164010286768101379078059724629535782607694794689046973253314848363840037287750144507636325546404427112310200041125000806508695473601199177657395455622034649210122176227042064223742119525451624124109923144587882642469323713762719371343262457439900749022905086710837267603135888315029071253616571978812532285698578536038866420109641826143391000952098963204273494219673868680269182935362718134224966277224825539666710589904210334593571775995892781309773396414498788565454763201921848612995736189428067219626857347609864110623012988505723740504322163932673614113483083438076907441152901059387325183585016674154107339753127464822873010788786134189841721422991697947111928931688093708209767480501079981869053733519191855627013833192256458605220806209402729789806298856815247970686687216831790820310381292244895265182483395486710756104044630453118026357187209195219123885685168588222719418809016085040603121160780336157874757951857156152367900704387751151448110090472676026055494322682574024050825517184376092246314901201642139957596110955804128501493166096119984492838859387686416087016086066533170640275267405716219945556200731697590388324972673438436277098858028561278826296459242691354010424265173881775164554119786140511555097885800330830343738557264109047013609736718653228908905754498252628015252461812449670149332786775403081391207472428666799911353117884631925567480690498804045337464838777547035485545017920846124317507169689433695048469623329710655498795075026523407557965145347052100017833038353573251385370374536850485112535803967965159064433404431992021567418131498246461610268408185677163710412411118477915805703894247092376292381605530552953862169055974757233923497180026286050673157495613730753487572021339706491891864491821775385469888808454929840015629556497448895853686739703783126313031660951609911482558592509224177533732351454053932026156889729031425)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [766329988464554142361446062559450818413631241175608015,421298182992967729074863010558942142416145440489887297725291997906,766339853600606125956143937432071653324013918720273181,46773717442720456406283881599269435939670615862094,421300191665523052812707438009563726746933129958021618155582827455,766317930897634753647636822014179718463599092819733441,51428246052920294532801200928658274737467109557972369182469073,51428246052920294532801200928658274698776170668011007241006039,1897340249744093863296489557464101346810599241569405536469168620168697860137462783]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 748635238980841139563270123582793075731628887784255495591703599144064411813675118914139615511034406931645319651964387971344778827470154124862896288857045337780634175163969715612428253099560642405976581499043786364350626254648515575046687391173727560384405084674545605722216884931597805494295669533456506991025389133025532216757333454846249927392149682668653022963835894461468451449815850801897317967011837096641104200628779763173051939067435524491644509388732415143573546657334570949672723035148425311294439638873962362094616052234528154648416625644330091278793692954359740114381708181942788487970470962287316724877212230916715599484833069740406927205371465996131290821999137567815164951953099989370631794014751739707504152055894095762787960277856635381352963233671315102968693221846970658180404390854599707289759628814800957932012183946117448862489330210035248320197068597365132084957908609194677545316170394111793150548097515538402020643866972061962518872859127362100422379294782772352490559339279613208506985038018402398501527668449211537458584672156345310370450319064475106457258674237677580675440310152910076915000590956223678291668155678846737895946496854756729639250127878470138651099326168977893762072313257183426530470570019528484983088794406802293937050560940112249811368304125281214466634201029682401102913943505988979652579066545621654244868189149776391253181012430049195782675521022602673190607338193147545121631614427813345646302835903770769577654684709807827792710976465204506278128562410444959462220571545569166379154518645692432158967415093902109925912911635941056010154670045149965678251052731142562306983938191950796186296927177264214003784071559104222890608298779696184368699847779412052782427801153670996018414690014854597846597573549173796550123498084938472807465712185777267238185948116515723281410019660755592701207596383854270609030375696530728024780904962722198643090574765920738415952165387636926071559688347458625265818246827896539342522806241609008514059092472232640390783992893197876630463823023829043651869829677096447687207612621403617162743967145185509148211559623636570586667224027445006406231678157735438895751601589855407678753241113469241913196496497850142234340454501526028827652384782177600641521853789986034673964827565760347037318048415756632657228483265834095780795713298984427528855390671283843384067633153988283387151681680202550134416718550070546300974947021252165946227206675739834750167934755885126952351426542629473597968247446851609760715427959544135809046314173372850109627418914653827166718808510081059128342289236178998821067130382519628971201567804731378184366082089498021375819903309510993907991302828089271349683357381814644680838134153843803588116147726396549035860022022492442399341483971265393030046447784279876591206898367578547640)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6277859073851518637522572392936392339976489624990986972382,93544669299027679888627541749777797664013561015525,3451284599555267217858745046881266328985257835719592734374097981451494,421300393709747133558461370363926939740680011033632877803692010735,304684728399063645894782193,28272909951364128293289596512684152749062708920097296193464493940765797619,2525623776427347999349089086738,6277820162831926339562613361655371594652335912044414807329,37488324114002411826469,766340220626292382109561077152621964666925964430585131,766317930897634753647636663515542286248411883542654426,37634745028553745444315,1897311298961018587436011620808508377841074593205510247155620490074847649825992156,93544669299027679888627526033742142673834289835490,6277676489913423901881439546964722853495500561972124167652,6277859073851518637521907616431608442108312839115405962725,51426725805370768604212754105346139241560563220643906018586109,231611788776494541675299659945934899400833319074071265453780522448760135921151]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 670879640242108692372824872896535218002884870966621568615639046320739898659498078305293016648784178606108979420087402075920610847518734961610922557457265044132997922654869895063938656360965808139675476800226468105060128629624670997506659152797314614310167822422827029510152421845458028570012430106627371189951113461447889248818472560727226939672264763702067841301168207399573217360234582826319930973681257797691836339179097860338392155648999113327513803675722404291035029192618331632161700228984290109833897908381205063438170746458382229116361887481665381170698783251975204898699122223215062045354676504992021565684363737095591629806788602547909133525503498151583098340619595757445388499207592406251863166049234551912760956005528144769965506031901438185490607568175777398769543465521826348138797156378636888379405956735577399746222073689460208244685194301235717715244222305592296931753211440127382037954809792008195824946813414672100270077710253473647460945609618168885985348993757844404191620524359976945584250913473151122308830826655861421655893314662276252517861062420623267873843297219644994130247578653608021582851522105858491929550255972622763247559082689587591471684399966485438181944256743505536547849940745550380787191043524925669427194809141844761120037946504324324618154462856077578042480318778069790766968619687237980666992808108582296136680541977904981596224765205264303996567897991977775824062866658416059604849794774299134302955100588962403185576992342729937630741857476120135932818079727612061205374618913865028526203362969332956907321012478364651456010215601419264129675628418495304071805505866001767639175266569599734064889428458267531857024306381870721231225390825515006644026038634229703124320377635930853161380568642518249585282405369595691117121518415373036869553056709937127671042326445756483824512454771611369997889946266962814568107851479714703353048106003559093998533484314038397144001952514983677794749725813341435636887247018943545129870090556858466105692824593025363857084113556379402597124352560175955747388409564966820766479463529191873659517174633436173197349854999882394110179487220028694719182389221706790070453147470107969938070039876895497214701669224210026077645841018597639078133855823690753867205836021590391846060207530615460519342563701095366041900019654189590564540053763788734338430447894484552743070859072742124156588175354145182311735014656424669734250612927046351537509681215054147567575522217393850117186138168589269896251678597205312211404648210886264559770251941626571499514955111857173076497922352875131538319373061681955962756276969200895781060915257557651179075442197217139449166742510461085019155762444745474702222315250644398674255143228392809316467699243970872924463075526928077917480902006507327170833900474237033242056127864216678417078362743277474134114907708900991487984634558273467468814239711062231802281788481659792566781245)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2080058390325826637983610346104371633106489,766340949726834124133332590199322967995122548193799752,93544669299027679888627522393535075835317221306030,51428221643751907862145956140138213762502840707569293351366326,309522349418468442579054263,421299991999890700417128431834566352656358341689482192704932589240,47375814720003722129200,421296777952120778780778472123953255891558651988668535278775742261,766340949726834124133332590199322967995122548193799990,766331449966191473264364266235821053959348492885208887,766317930897634753647636792314512537598998786283056952,766317930897634753647636752689547553889388764381228857,51427804694204525156809993724552275403385109625994287214669626,51427804694204525156809993725039112654994635414422216403496763,6277811183365866578495083918295005688704275616971797475132,6277823155987279593251789842881137164984164940447128399677,766317930897634753647636752698013428827600731161669438,6277823172431001701556640094272018662987526461557014703935,6277823155987279593251789842881152882643133409112840122176,6277823155987279593251789842881160136198051096887888359233,6277811183365866578495083918235577313263659676001591275330,6277811183365866578495083918235566430717673855493872725827,6277823172429931265787110624361224948510439340204727643972,6277823172431269310499022461749717091606798241895086468933,766340219555856612580091166358907487579804612143525702,766317930897634753647636851742887978214939756489256775,766317930897634753647636812119135314525853926319632200,766340221161510266874296032549479203210486640574115657,6277715402394562460441436521397803433495436290389919575882,766340220893901324491928554851050583938706302502350667,766338757474378127778955284664820338652905289246748492,51427633156480365375992440194899415402051170883140608825667405,766338759124655051206642873467789248383906308498042702,6277808190210513324805907437138555094035811402389358817103,645089213195718139293352132315253134987291710197971647064076889936,51427804694204525156809993725039162182269974569791680588722001,51427927425548091517341586859067756428493421213223202627432274,51427927425548091517341586859067815849614273893808270050504531,51428221532992371474021402445067508954365402705688622479093588,766331449966191473264364266224939540991196112901549909,421297580709972177440581405803743422112163877425421224105009393494,766340218976015458681873488349653054935924945179291479,645089213195718139293352132315254676638598145988302301411297636184,6277787238123040548982336845419498296010966340482158735193,766337295972740796876037080987241177287573408362442586,6277859073851518637522572392936377832866654249440890498907,766340218976015458681873488356906609853612720227528540,766339122849787460504684835593282072641347978278121309,51428246052920294532801200928090367260103119918562390305582942,6277859083351457691581541318974172454379318713032832364383,51426725805370768604212758757644698990878849335812097095675744,51427902773919140573696928658356285590843923285662765708914529,6277859094312719971563313205501782089954036037761853468514,766325603959642149652691451501325892105728385853861731,51428098996206095372058872599644802914382160886881545624661860,51427927428550746809649335669251316753915948437192332997996389,231605383173952464286622512299879400065299620769607372064937386973327564648294,6277676489913423907327288674966562108084224475376242306919,766331449966191473264364266224940278860959061283614568,6277865080258051069608940438243935689736393244991111999338,766338392098968795053225733727884760732810790908637035,6277676489913423901881439547558953418264703997560002359220,51428246052920294532801200927359437845374728341086101151068121,1043088755103505662582432752399690489431479959838831808709258174447571994740679651486077988863]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11732167205140030213795279118926855281354367096870934000714479637616885821661519355524276546549905513210916749631595541379106607657389499834313074754329501539398908455030829984746594560617464811204231706538379272016325230812975051304885521756312072902740332303737029483922097902547363159048357878776110889338965940172402799155852324952478010785592099715751481514172739399733941279335137638728979949907485025358368877105467920960996136202340848474150875628207484391034790532375807330748588284878088026531761892846302959435006557880112014198978053407145174914332734886052920362916201345163895294133454405975337280456480902757825105905214955659835024958317101366436435082478397985733982898595371143823897234066126531637511956854465182742135069462939212585559723202046694017777482549360668896331848358513563082870586438040842193101205746986354844210997096309867324473200497284679048158563820237168088590306962915889637216202129719166890268028707343746538033124355342368048721264943265868076304913401765122538138735821711173145414029160776217119823589260330621889252832962382301680015734202637021055945641839895846074011331812892189342481274827903433172067628022362821595303433551548139937737269038202959443992330495519730295480139884239927475782330367888185546486339970084395615837833005433083196859546274218679017408544696240603793099456434292847187277176450748733693881286759067989620458413806761759348529774523526748772760373640969730094336426681479868317074732189588013417753220532228577865652207095596586693035562062428374356057946654405378534913281421447340392436651845491546039550305011199755730040966125755115051249443689284604629514144706371105459413338409841375341701624097898366802803899260058783738194908394386760547723996725074721425600348126027623750595899586023872733816210175679214024166735618110783878400923722917157449706891641041691225857560705988557115447376085943184161414764413429073999166985290730732424177438772450602552765654292892082538935995915772090118326947994515568983284842014623828901589601472118785141713004004420927299148275993946496169386665761235004211695406912437038659024350548922185761503199339331640499318335981080229801268282978756965589490313196068623491769780318516278025874318888265281910014581933628271789028540849430766780886693325927265359197955655131155109679839753221875015555146282318059206641577553604736835221581599382340667977714115134909349030667550018073115717405460276594618490361908358388047844024617083784403074010769377550510479606151082994444290909933223625777707551356841786583695015425492958735167392606192944335287354279074864886595287332579310264851290609777250780074016443079078647832511114972526935629771392062867949323768189672438865734623009638967926241752560287596429965077108307460226771564879449571650416319279641422637084026991255635792432554753567126889028600279973253398088683776767527816429812936157573194434478690833267437828792125114154765847409166116015135644090214726005889633546892558666568025007635519290517699333380585944280058142013848382035390493936794085119761735359667052357059491740851676576183341803896845)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2466273990020272877568820818028,295009336624980509334483055,25962752094399687247816815367073913,6277862067006871891211084097578145847121972430720723759264,78746241845180436925458023964264298704502497022663327904346273,78947109100712810709900769225807171834966616352153725146411170,78746241845180436925458023964264486894360125008479322360426661,855663428333468638880819778696299430644542976944117436624958267687144163075870317898228829679578346467495,28272141500726619175613099646650394423604441668187115537222497392885936298,28272141500726619175613099645981372078283645113470207821993043247452041387,1897311298961018587436011620808508377841074593205347948255039055798290997681500335,51428197013062986824357733460255014693895438000190923989758133,26043574675327518334531090411827382,6277862067006871891211084097578113197122453418793755226295,10304583307029900516083010196451518,1260270776550695651383026513171837527790980442929541328,1257883702847407281449993220339,1257898209957242648199701639445,421300393930570164361651798202853598339134025355505041294654091615,51427216215916832655488384118320214708467078364657194210603448,28272977366032101530220401002048710922016235322394062382119640487733015024,3451291182378338802466778836374595239891938663199847486175879279587831,51428246052920294532801200927359903382162026337745140039201273,51428123552052613465324875786194491007243571371293261297529339,15543196623104898035937948386037008191284399847376691225157924656423202476384202961407]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 81280095304483892680183101158489798794383160803759313319298411753528378966373745990078622987303523794793166852759720209813393118593874743735783320494747971829244236793687541641055389546967414526797279898604874985756647801264804837574277500034946665981613688858268036495733049351901972504239874450081024254800239889276184735718531173451947291579816977127400186214427016881879341902567595571330416125345154102811520952610558956602804458800569322770864621221643037765493929527208533267213153066184057352681653849078787906882729443110941430851769104469800957866856054955454701751417083015181353210748653716428004235714791695320938842160726226928244600075751868435203742571006073208983371302477356515052186485299320082141379820445313865749609054717995483810373658684446235364611041754244618415739576843627370436203834410852793607556390719352889977199062501475492259201860964533843398043824752594951102410957991761795217037138391592604001227071268497028666884587612692944176551009093557849869822804653933502386059887998884315326170504931442301282466636122492921065993795605232236531795081920791896171263681444139998034702877291147781103558252732965652862768508223894915550875241799721936307188455748546035388501956540599965173183218619649929234886306002059529546432883097372587808297156231243648738970518857512487969912811583726982731364439290053047843607144582351846636108139560286187220125599245312306177241521972808904374953070379179781640896816784338109716889485134926469324621835629795525014552796257008174392768007591191410932663066668653488540676372502006692856553752720006798769193117406261027726919873828601165157178898470594874394728955132141575868710727916407136470356540208781620946547238152318950133058981265630572636352745104808369198158586630591317348320652844140431450969655611711707176603316996729425107754791893837814725320150796838861719879236452485629121117022339671029434497764616037125469058965394909400360450863363973106298215773616441351003188204496100201608041548263061058259346742226663525515685284691994187885323477433991876707672557207158154001128104776737032479764462760056115695109315879787183838380376601116717752756194068588557407487684031356936680618004976956976990912314908574822644559028847440026054428206461418568006289808334672832252842742533741544031746833859656152424594181271743276840819860155996551566187025759899247904745967035980841373881930916069080164014399075667910807169934890755635478256257704333610624530874204144726383770852843119989674853499800609143180172041226784806942519118505083485822932591451340398329950187998822601663932613868734135679284025953174903286458405198731423866207511285128098034262832439409728424015010815803169962046240690126545621374231303939720062462965764611439148616402219639401767780500863373666315549605992563560593575026043412034995015626654415326184794322938217831315853840422958167967813346327769056061976765965889154249007351892147969682486419746527700726350307056117875240)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [33059411797997385593349,51427755732170718179223045547539949161549676556488300045447697,6277832135453339354319984062617541206338035951292258365970,2436561008569273250905637696020,309521760167592153471824406,6277676489913423901881440764810521839342324038557496160801,36749337333016076431906,37487819466751489389091,305885979634685230510649892,302267762221753456221336101,284125610047548080298373672,3644649025913053013596536549929,421300193161418310845809968616440785450405872678058393108998959659,10304662541237634246401288803168812,3451282953047378942051952699296818892533610107877845903359874465444397,231605383173952464286622512305360655707799240966132758813166555408813286928942,308304126421817465162641973,30505942512520507894598563736072760,3451261559479093412119859026943987028101826620763915656844307994686036,213351479175094277214083173126054523522,51428123453277025261692532260084806320125495818060786660455205,680645160330626596670577655255639759172401,231605383173952464286622512305360655707799240966132758813461757376979914371932,212686864563107391414068152513990538098,6277676489913423901881440034643874043565315793100494255030,3783299521305122719464814523320,307104351286267039396541369,2416750341606096287780224250811,6277790239317188053101492245846710370785218684719727555518,51428246235504232627536841395428766046615960297210512426316735,421299992220591018794395488876934914866638883444976930481477956550,6277802213400281111150689333621677101038179912667100001223,6277859073851518637521907616570261358450822614430306448331,51428221640746694941972878249847668175158095014370845081220055,766317930897634753647636752689549472350772430174598105,127330109599719675452761811594850131665211576014478989807220660401425386285060194799891455]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3021456127293831434424000568276367473780345808041208124443087361472554151311432809489356044424038609880770743461817393513024364329594338222708441982734260046407767332226883059641822626238222205591365450900881285378971118175960798678713370069565647285750425882066289658658460205725920813533338217733312704348829942092389149293142828942767906264614894655875114290778823633066880401473251423754473265619109081775538106890239168844312660783784090620143076936943598400123072600173696200547944479555550034539121035069571641680967112363245407889829631059082844728068027468873570067752457716346531036595605478818066310637752071534719699970210996755543116906127499591254797680545585034337096190611599838841754886201117001510461439492053866245540211864266969033242461208076414597081140606772053205430843783307467054400511109845210763593240669833323328719243382124456439542113588474913586786792677421424632528334569662103413549317831132256256105750293781336732788526770245748992602269681492318021435183701950573869044653865831807675474339859087272054123558004997176971167432261696244159182368626653851518852362413904099655553928424673958411331018201718153413118334168225000794283310267940718034484624822378273450834593889999163859741999596775111510004959628629540839513775555293046561150697039188315605876819404071786185244114338072797861969739115747484578472187254798143750796866054127705163929659546194273554232598443274396242392581647834096960602615106784167650803371396609435193140988071758903267986803626108153922716078112368296236388728749396583527205724806399227342421700570841909663267606422199884881895900150017023930970139526348418621527536127621623664599724599144244759432638640984259117297671930614280000489223600427512889223363710943405927568228041836710979616879944983402992858742566149956281378493010047029246448205049453104065201922433552062201446356446734717632904338542830577362310215701014693852552878236461377672136783061832123466826137313129985037123298964781037141997965151144654227922044132331493571051118949179035795508396416221904666625601327888757886529800765851797875924129552234084768477598723385403972232843018434276731575831808778477181774535769293170642182642651291432696624564405794859026392579745916195134580533646591883123933732066260339486457065473877970308021790404619456432106594643780166827950532578388867610598990822504176077507482187631584741374814208148001213634247419033661174257248095035543559993264903817257855032047408717110723113603653223483370749273912143142786944370996485208071676920328032022142151293964248870545318850980037147419308870497892119999147094240432276237754517078660506990071023154588160164671142562452855420591861883522892854834226638451778520911263087627560254128955366860824708563650844914130860890422281194253080225371607696604413773557267606411390753537791625045712687228957323675127853473479022783405607978321675865998776307736881751579024811136265048762624213760390579747627407087964737522019504812891116299723592920750390174024651662417950967317052385795340534069130205145606596133122471476097000142914438139231093308)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6277859087005211784908798614483357931537853395308941063179,20771713123198322489190257431294995,6277823172430511085162272420562904877185528197603883136056,28272977265655520040072800928726151710374810725211227460841980412543382680,20771713132877550483617742307865754,6277859073851518637521907616431607226246139143802449573040,6277859092852690205194249729901783669866331623261024990388,36749301304219056878774,421299187329245390943785224276609062245036526172632505353201693880,304684727138066730312479930,6277832135453339354319984062617532742381559122991271294139,37488324131624394470588,51428123567030448913571749045362256101957106769300750911583424,51427657673417325735409738831378877218999369804104653943518401,15416493386689754228425211498804418,766338757474378127778955284649103860276057340946330853,766336930597331464150307530043062964922282771030652135,85080896432356078487890469630212093173,766335469095694133247389326358224198107206938365179182,51428246052920294532801200927359903378537757636095277014103344,1897364677730465888506265410844237762141750252270375123580904948508311838631310647,2379064286674597871246128938530790104968695730836661544691475483078930039265211707,51428246220538455861268395513023033359604911524748505096566170,6277862067006871891211084097578113197122759670168707577292,51427240735845486509710117852197167745662508883170296429721041,3451291179766696525952668336371750631330533268176701007842232614434286,231612230569147161303287350476860280431301600648664073468040761091598513518076,127330170300720909610705174191875462482166936791373623210905105026498563071412317511792127]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1961755118543726174475093197480184054084939608544666894671688488714430797002837848779626532691680421452080004031637526919152591912757790516334307794332411125966528874056601656366669782128355594144698702374679824942712709792516249455988075278453385141808556344577890440412404579072269944254163410579754949567214540122971582523095220968805248983194153777518956028866188426432037185541820592403754182528115989635815629483521450522997365116164889816548008661631249616508003297986143703477581647069682539795828669324132124212827675217252745195973120372373280540958113347141277075048861322537494077264306735195259222254684969166700447386834001416269119419341884259462821672023955900270513503652551621336262304838913379251382244344146139264856835285297547252993293556361165467298940827677950793870834686244006952665672125210704156076916899756629535777537268012896855436379713762981408752177993035210389340295278983557292835145966058063747877380114538026317196823944888682042802821446211295892692597767785917009179027897529714436787541908368499223887895822321861821458647129606777432203963139833399213113737151966478747492096986412866474870509844252746323408523849669161220507669686082913700091017121056843178122779475992261513678265642797710857906398143754845628672771085220448073229096260518006552534845952470047233074163206313366405576705657126282121157763598170718800506540304251374831015100380907103699590657228793586814078628024672448072315214821546683357244530953206986290236327007107190895913528275700482359017695296380847907804812548030181734678958183618534770698277353500478258875997170654679819119006967736286959903219778030830641535579726054650031928301452735458099103071051619809476252945179796337405428374409029954319971752915337370941604166707817783656524492501131978766024468471068681084467487510892565924515425447451200114439734856324317737074044087181505654986405332288687362993189256790056936647621555719752136388991510371491821225629405819739391572369399038330465222630963618727529118027915496556379638329693809546465544342749625422499385752004369665556755075745244131334727478759519987336946390513412169373893692831673095696690909124365558534190315609398379520457311206958338459363723903244972222752237171269004620190215100753012367336350555848973155291366669043961385170536968916143092147319107634698752806266003043426951195851063185960494373514990659840071822596912062287917627097289636535491124446148190259015790702025542009425727547194183054325685200674470737037100778515376520729350208923032665495662226625303314164964194862205098872097784282403143079105500390458685809422494341660034690466704496695749854849510032275570129048684643705620658351171095167941461415572746648508949517946754679368346965343397278542887521362470007238891434994412650811073350213984204085102076740541503075098162980146707003520130791529608470084517367477240974080893041773794577276585350616982362344442822517199112123565719402408637742529295901428201694239728041585696077561132)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6277787238123040548982336845419471699200212960871285962260,3763492480381408793662777603609,6277676489913423901881439547826402868412228795250537936410,6277739347637388489954848370629537078326735968022194730523,6277676489913423901881441251588449050788242563512868452083,6277811196884935135214700645689680694325823495701472917236,766340218976015458681873488333930526027020820145944310,421290349170001966497269743491747974866738828778248065608751953658,25679903520584933619451,36602447773617727256317,6277811192865805632554717620629547404356045191647658424063,249915310332793356762895686434809460480,249915310332672464180934190516688697089,6277784244967687295292495587768138307798050200047022159638,93547211605759048801142002520640975755605527410559,6277676489913423901881440034643882508554810289529216219008,2069084293729183241472666051686196764882900,93544669299027679888627522402537465252256473331669,766317930897634753647636663447842145202087470943877078,295005647258146966304602074,6277856080696165383832731135285035981492511380236902774747,51426725811357444864546331095931965039353571380676615520303071,6277736354482035236265671889423491498438027059057205884897,93544669299027679888627522393535075835317490464753,766340218976015458681873488333936576559076996878874610,23071572159467207315039856272467817806483639134237182476142630040393216356666450032634,51428197013062986824357733460255292063791156664734582431463420,31436639010990706178046,6277844115382438967139304535935931583573416798501148211199]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 5151417328788532500142165878983136628381465669470108396146315517848871061823114681861552534652217562970108638380366335204177057967522810337857433437071995290074062235301588486577333692924811381753134541131788607595995891445371618167071854458129562518639692061977911879351373300788460493591036847552001709907237631512467632739986759655741698555373243727177752439683281874194711794722227082730723635234802897639352739143786431770724124957724166771608773147564013016603848981518923008344459514243516628022932616663002199007483732372016663542920358305330232410520349254854739108609661890543356289080947287612606803064674209342994635429136173746375937476596510657746946023636190375478312887904596380525754813304741011266553325536036745994832225295573798142644462552839583910775173478208332301923684859248623669025787472260304418076899880856878014461458533217648296632791372768151517724411922501646272876255886438248441276699752362282677443424056591602279673599963311784576444757777625269098788635870833787368708961732613124721814909218302224189604082973926288089801725004253267872058947696130892655496882580062816866836423386439443398655781666146473873945169589363948956141326085045450332030888631253603016042468853811982889948126835127584756213947554361463287011501636575640123576583131582188400463770308166283494171395118409338020341170456162844627476831614967257265262980234569331747033417031887323273354211393314600419169850432759311231350717858909072908503317716908737882908496294193252413765122839555457234225300748232026045687571062340802334264634617690537470894818456789072922607105241831781712146390673312505307406488289980776069148339822554795958831825313470990170179500665515466346614259364418439022377227421130749275156708787443903132650571279904634442271736128465801500537270842002099347252178549951748012564455508782596294032598637249411310077887953145545063189727049988956030434599787231816423503254514410990043125731696251842404503287566979277224415760028142545578574790069679176528829911532080819095994467582409588422783372175574623299487569392748703497289339526549540960319591805552257880071524325020290307674447378139681486473489947925889479850637336706904657856063610046818220826672605175759146388538287945888209632720223088410935150270291348069350947608742385507361236847033101500179339936767348373399094354483110778932364900264495956832730207440009014510175558360539616336292911507245261237279807242268025679177354023107943874076572362541205015293084860148575560509183998229374105539520931114439728264633203881232993937408089579575025260243194750985145724660754242737157545279263187167046489124798805694495501543162566515657224385604902411450045867856140449584252617752504170721258155790588061067691518823084838371748181713375024344071163405935156926283755177337792799537979570607380709157587599603862819406225848057409420301365453060353524503001190619765977488160108708081685754642396572082558549261493057645961769165482924128089688116863583910127827665561150840710522990680424882654700211931050824559261680453772)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [11419027014041464830154726854679574686928386316]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 269 s20 14336 (Replay.Compact.unpack 269 14336 750967655575137790938803657374623561812797733778687179019508227902549803841398123994735607195662457218771957004324184356850888707743549805099797733070630392008036205013757121606409308645763636054969383891289665994583698205715292491610602262282604886272147036432887342186044762523814927121416173870739578268470012074220169676314532813656675495455045156212833285527730336392956042072500666756226007935566155382663349525218787288299991725862842369993714691222050477743570018696750679559052898493518061373587591301465023371510032954734629825904586213132426784074808529962625144852118560878092653586496965844876142280845353559734591963405873021646761699432025535631716052073418374869054272360255323149079658606197022069402537686059135994303780783569543906726059380892185441090766939094997674052858639063721018928413798934157820700998312083475006716723344339059826032625903126351103827917902271357492373118508529952693968241266032306022145349032015737412065265586195230086686891819678883429158169300937866071418590331682478399368494225345694593192170452635466507884934737442169893166811974981941991156843799598639403569347494682781739044804104460897715036315609439213623276398783870461999147720804697335424561717079236691908124836720571497992882320846935366767294910924011881552797436124175191051506723416665628912187014660024969432494814463450290030378750300366669383682163826394983109576793103554277743726996275804334555841190639400380931394009543860340273056081623307495559899729008416697147850532018193950241360119807453748331988402164123288260641961682058642)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430451889987267092679632144249933182575987383863185164468224 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14604
  rw [show get s21 14604 = 115792089237316195430451889987267092679632144249933182575987383863185164468224 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have bit2 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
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
  have bit10 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430451889987267092679632144249933182575987383863185164468224 : Nat).testBit i → i=29 ∨ i=41 ∨ i=44 ∨ i=65 ∨ i=156 ∨ i=181 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430451889987267092679632144249933182575987383863185164468224 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430451889987267092679632144249933182575987383863185164468224 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430451889987267092679632144249933182575987383863185164468224 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=44 ∨ i.val=65 ∨ i.val=156 ∨ i.val=181 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
