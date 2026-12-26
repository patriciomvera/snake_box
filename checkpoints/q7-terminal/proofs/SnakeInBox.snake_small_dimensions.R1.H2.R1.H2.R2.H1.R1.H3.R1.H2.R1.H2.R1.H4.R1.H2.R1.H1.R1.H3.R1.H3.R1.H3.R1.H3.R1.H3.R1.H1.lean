import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 11545744547843))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610833232003))))) (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 42334217707533) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 86321394720901) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 1171471)) (.fork (leaf 96217938927759) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 12645793161219))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 46732801122323)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 7822230218758660702340)))) (.fork (.fork (.fork (leaf 1237015) (leaf 47830836387863)) (.fork (leaf 84023517546408279781031942) (leaf 100615985488019))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 31338296188951) (leaf 48932092846103))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31338296188949) (leaf 48932092911641)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 1269787) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (.fork (leaf 102814874558611) (leaf 120407060603027)) (.fork (leaf 120409073885339) (leaf 102815008776339))))) (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 51129237069845)) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))) (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165839)) (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606218076311) (leaf 7010483411371519295630)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357631633) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))))) (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528894275619) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (leaf 95119098552483))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 125906229436579) (leaf 99517413531813))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 8412526040113556504708)))) (.fork (.fork (.fork (leaf 1368103) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 128105521160359))) (.fork (.fork (leaf 128104447385737) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 1400875)) (.fork (leaf 58827026571307) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 1417261)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (leaf 97318390243469)))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 130304007577741)) (.fork (leaf 8707709976289488486564) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))) (.fork (.fork (leaf 97318524510375) (leaf 131403519221931)) (.fork (leaf 131403384971431) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 62126769446959) (leaf 35737416605713))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 63225610018867)))) (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 1482805) (leaf 29140480991253))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002857884217955877012)) (.fork (leaf 1499191) (leaf 7010591510958326464662)))) (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 136901614297257) (leaf 136901614280873))) (.fork (.fork (leaf 1531963) (leaf 105015911211163)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311925) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 68723570810925))))) (.fork (.fork (.fork (.fork (leaf 68723570810909) (leaf 1564735)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70922862567481) (leaf 35738221944865)) (.fork (leaf 70922862567473) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5302198343) (leaf 5839069255)))) (.fork (.fork (.fork (leaf 6912811079) (leaf 4899528711)) (.fork (leaf 5839118407) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 13490512007)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729796874311)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 110514274869385))))) (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 74))) (.fork (.fork (leaf 202) (leaf 6107537483)) (.fork (leaf 7181279307) (leaf 6107553867)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132727140427))) (.fork (.fork (leaf 59928820162635) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 130305886871749) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 102157552558725185994768402)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076869) (leaf 51133264076821)))) (.fork (.fork (.fork (leaf 48933972254741) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 103972048106303450790821912))) (.fork (.fork (leaf 136903762043093) (leaf 136903762026697)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371)))) (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 105180088500219139439820828)) (.fork (leaf 105181121517887267174711324) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364451359))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 140202699612375) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (.fork (leaf 53332690018385) (leaf 53332690018337)) (.fork (leaf 53332555800657) (leaf 53332555800609))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 63229100073059)) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 8634112179769926238370)))) (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 59930430971941) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 130307497681093))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 62129454243941)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899561))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 61030211084363)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 1941613) (leaf 68726792478821))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 139104127639781)) (.fork (leaf 139104127639725) (leaf 139104396091621))))) (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 62129856929839) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773452463)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913457) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014928))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16846315747))))) (.fork (.fork (.fork (.fork (leaf 16846315731) (leaf 16309313747)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136905775456473) (leaf 136905641238745)) (.fork (leaf 136904835801273) (leaf 9445854497302812360920))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459)))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))))) (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 69827243532351)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))) (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625))))) (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 3162371))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178761))))) (.fork (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3326229) (leaf 3277079))) (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073)))) (.fork (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3359007) (leaf 3440927))) (.fork (.fork (leaf 3522847) (leaf 3326247)) (.fork (leaf 3244331) (.fork (leaf 3391789) (leaf 3440941)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3342673) (leaf 3277139))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285)))) (.fork (.fork (.fork (leaf 3424599) (leaf 3490135)) (.fork (leaf 3178841) (leaf 3227993))) (.fork (.fork (leaf 3277145) (leaf 3178845)) (.fork (leaf 3277149) (leaf 3342685))))) (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3539297) (leaf 3309923)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3178857)) (.fork (leaf 3309929) (.fork (leaf 3457387) (leaf 3244399)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313)))) (.fork (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))))) (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3506559))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12885426183) (leaf 12886007872))))) (.fork (.fork (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1138767) (leaf 1695883))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 98965710602256))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176)))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 105563317338136))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 105563719991326)))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 105565196386356))) (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (leaf 123157382692916))))) (.fork (.fork (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336)))) (.fork (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (leaf 14228774996))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 29, 53] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [38, 42] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.upC 62 0 [60, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 9 5 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),(m.bitC 40 3 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 42 2 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩⟩,⟨⟨(m.bitC 43 3 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),(m.bitC 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 48 4 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,46182978195471,151736094461968,81369497767953,151738241945618,362876690927636,362878838411285,50583172648984,59379265671193,59379802542106,332092513292315,340888606314524,340889143185437,464034445496350,94568470122527,367281180872736,376077273894945,376077810765858,499223113076771,499224186818596,21208797221,23356280870,27651248167,19596021800,23356477481,23354118186,27649085483,55572729901,57720213550,53959954479,57720410160,62015377457,62015639602,57718050867,62013018164,230917039886390,160547220000823,230919187501112,178140479787065,230921334984762,230917037920315,459649822396476,477242008440893,477244156055615,512430675628096,477242006474817,24430153794,28725121091,24430219332,398961164933269543421546566,55572860999,58794086472,63089053769,55033827402,63089119307,63089512524,63086891085,34536232497912903700559,204530908565584,239715280654417,204529834561618,169343313154131,239718501879892,204529832726613,459650896138326,521223547293783,521227842523224,486039173369945,21745864795,25503961181,29798928479,21206896737,56109797475,59867893861,64162861159,55570829417,408630210234900743977504874,32174977212080062009451,208931102888044,195736424386669,477245766996078,490440443531375,543217001664624,477245765030001,490439906529394,472846644777075,543218612277364,490439904563317,543216462696566,208932176760951,204533591281784,490441517404281,486042933760122,486042931925115,490440980271228,490440978436221,427975384820241810414702718,34536448719079703908479,244119770468480,512434434576513,525629111111810,512434432610435,525628574109828,543222907768965,525628572143750,244120844341383,525630184984712,521231601340553,521231599505546,525629647851659,525629646016652,516831405510797,552017925083278,31947657359,33021399184,31408623761,33021464722,31947067539,31946543252,31945494677,33020809366,33020285079,33019236504,26577834137,26576785562,22281818267,3664450022650534889795930886300,66311590045,67385331870,65774129311,65773605024,67385397409,66311000226,66310475939,67384742052,67384217765,60941766822,302267762492004626020765863,274910391472296,266113224183977,266113223659690,266113222611115,274909317206188,274909316681901,274909315633326,257312835670191,257312834621616,257308539654321,556419732115634,547622564827315,547622564303028,547622563254453,556418657849526,556418657325239,556418656276664,538822176313529,538822175264954,538817880297659,279308438048956,266113761120445,266113760596158,279307900129471,560817778692288,547623101763777,547623101239490,547623100190915,560817241297092,560817240772805,560817239724230,543220758712519,543216463745224,279309511921865,274910928015562,274910927491275,279308974526668,279308974002381,560818852565198,556420268658895,556420268134608,556420267086033,560818315170002,560818313597139,552017925607636,552013630640341,218839483159155665702949080,2317670402008590994683928187099,290175846307156131593326813,35421892403824187412704,2476109802223759500190707257569,309522645737434884140306658,3367337155829698736959615799523,30506011840789485172599468301488356,25962752021863695240977312612389093,311907879299243541086212327,23909610725211147210984,2416152810,4026765548,6174249197,10469216494,36780085488,40538181874,44833149172,3490025718,4026896632,7248122106,11543089404,37853958398,41612054784,45907022082,120960507810051,116561923903748,116561923379461,391704363136410020340699398,391706724319651455163306247,31289353326164871090440,33650536567599693697289,394124871286943072905269514,33945864629959086248203,191337842970892,200133935993101,472847183614222,481643276636431,468448598135056,481642737668369,235322603573522,516831944216852,503637265715477,508035312226582,25962752060549764190503219527389464,2525699939344351588937154498841,2525699939344351588937154597146,25962752079892577304348280902127900,101210296606,3050428136091370625695794991391,37635807919851809476897,305892768649057683332469027,257527913381994995692802341,111947714854,110876397865,139587144321126226558567657786004550357399794487595,114094936364,4209126706414113260082641113389,29856974723800339790458176694391086,461828554846805744978694448,461828554846755158853521714,473913975381508598435877171,494455678061052546466844981,3644784427818549221701916823862,3723878398829110705291095970103,113021456696,102822875449,696982703006230876627884922821027457634621,116243075390,24989077512599129068293972283920703,2416744296976998214624686018881,3793203039553154290014651683138,291385511383846930658562372,461828554846805749273661766,3060342529211794655077981491527,102823137609,2416750342639168027681126224203,102286266700,113023684941,2436495720376259463441191375182,30550979072081988686161,309521760131563357258617170,102284431699,3773395991840173693419877044564,696981374102783336584288512231770890441045,30551231273664879989080,110337495385,478750269027835068952154458,484784271504135513069195612,102285480286,3819501137640591712,3773396000105323967912179667299,37783490022612003590502,301050571450086497807700328,308304126367774272855937385,2525627403204806843238224007530,2198811231504886504404969623915,113022505324,37783417958417406103918,309521760131528172886528367,3783299521305122794240196153712,470287788290532664729211255,105505984888,8600633083084023788327799076557178,470277161668759962972721531,67797605706495997883648211980384342399,309522645683378482124132736,2535602259293131225968621687169,102283776386,309522645683402684265075077,1881890119114936044387171766662,83086648552810605844948581005076337032,105505788297,3723877189608053071708579172747,461828407236833154376339854,3763492480381354750471275680145,309522645521242297663721877,10304702164991478401066422056653206,111948763543,309522645683343297752043928,10304702166201142054406405964435868,37783526058004213338526,102286004640,111950074273,3793203041324257920268678074787,102284038564,309522645737421677652578725,2416724951802412891149093212582,3525797111177821447951515521447,308303683627891108053062056,301050276302176920407773609,114095002026,295012731672674566863458731,3723878399419406515654096589228,2357267556681259363553881133485,270832000265732524266361263,2476106174708268746176029594032,2535609513438380752900200042930,297430878405763610013012403,3050428136091370625695795515828,3773381483992360453135567819189,2357267557714277038278685790648,2535609513438380695726400180665,2476107384224474260748643406268,696981374102783336584288512231770889916862,37192671561568915329472,3763492480381408740881655828929,37192960000856571285956,37488324078818037895625,37487819638276377055691,37193104116044647141840,3733781915305984538622387294673,691534197451538212190534726467527252087252,3525793483219698919142050632149,101212262870,5397422868257550026249611619783533401472405979,29856974740725743986936139547644380,696982703330798953933988280747377105998305,30830530399284500837764638853992930,5397395638355251557166957296275062692178432483,37783526084399740719588,571742174276351265276242215810086587208166,4120019211105230444888229417447,2357267557714295065874019062248,291381673758449879160754667,4594126867935236591,24989077542822864908519858592584176,3773395991840173693417729036785,70456386216624323759461067773664432629,3729391757939380726,30551177281039104840183,372358007887384040822149625,2535602259293131199580342620666,115170382331,37783526084388465644030,37783526090996810486271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1531764487092054720010482545908204594027171590909390895578137398570440203368542717203844294206414154326909427113603462543139807030421873277022100067750884179097212046610399939698947772373943868843516897006315508410145801653863449941602900082337061077421256387870292337732739131321526498357369145665869745558885774048963152769198181291250970899822975921862997688645898363502381590821909978756937488628430213531264031557461603080341898964294323045654831333699822361582687951009563549891173000262637771211708169774535835062562321760170051297093191992627587549829507503468570111999713795232786880589042868934172307689600647293707645576325794729027994229566737810625405936111053270727117055184455734358745694189631304063341724775794413187208588709197654699701052568948212555683428354376091057227271547969527955999899053707579708604192473894064014762660392391481203988355083028325818462074273940556858326479735878621073014423801835441749534358563223839580303555227445198475652554496921964872287599085950419868755944371622192788217372847518294920491786486235663292883441387619821050233899099295729697752804679653390939470132866077074915796547049385380124867010458298241118096023330656807461232695894509775084913447579800953490307786015628572998392180672057024060724032611980507614015051303596650409537471615077062064022420198657517754770307607401642247033671141542698322221538108892083103713216233789598395615270141517239020520021459170059367828803910212213156430574943783295262064437300975885507455460370411321029263962332253488321546333345362337187107502444414237889910517130171069188758859260985697605836903462403741618033533690859355533201651830232136670903002612896687941798178386937886153511536929324951568675883883710222512713089749558781425349505892378796271274844899076250688747714274466106677706937572115757606107937378804944738951397488237347773203132344536716495487447947528659559981531600064708105552307762397084371126163457134326861474940297593316892957213319834366693201544311037359857941908043235347137923021138619386277874214106706790102284920985945351696428312131394956932367743320389995637720806782916625920076637676842831228412617045367317934902602008727739646638286730282698719650954894687344748613883041958614353668417544243166340911180107434890461817523053989111347271929820968031245131774034210446207617849721039374730371247687232185733082269051853219851724903513218309876003672884452534682094337581747752138727078969074657965951839015070292089677112370276156866377296857077585468949362215409133549621028791423486312866797330494865418437129158507475149906493340313691285101629751493843997654184851122672865764626295155713874314942273371417974041012356959068324142195175138051504406052250655115475964370745264077001930139075228403331645891068004196716303258685956755888079408236610292376909711498018392366140384350894571130000896945355296375676739229862096766896560051960117392982035816364022603595975926310288362284417058694700796859335216122250537578269640657885088854586532096334215436019755658077036262846154467284692905925841638082240263826823051915078944619190292616809039014366669636630321994193053804735328197385783425827673494703077219206551459508405411414990652100297676235223830768604896489548491097527822178406876071067364846337061109243933210663419355407986435986022482498341955932030863126428016133677806982572228092182507073048222260443325738247242081047929886248834746743939113749665916762260709629793654073922761507353614468918210575465974806045053587049302477931398292137116698238664935546208567232020825401006064419358316856270882574551510170343551190806853881270740811586452790938879531477969946385254403748353581915849567547486241165927584383571905082825043281744398126179925471030280606501662752470806053634598103774088727178891435003224322796381554786055527730151934261017021811556526451571704228959278720740531535169635888813533285186878253137669307541327123864701033001010850925580629400397477006875548555869295069608770112154007164467936574297327159476355742622269923532653710639913871196115967225713855636958735545876107762647372824105893834303078639222484329762146415349325598054618782441214741239823545533641615161614977718737539902537420063471045124726360006791191878200373076909760480465532082087948280721768651135839327770909548439406515183018189674283552997829498610530444359809532707468558204930)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2436495720376259463445487063552,2436492093598800619557962945025,461828554846790351815905795,37783526090985535410692,37635916008439206875656,3783298311641415349487571767817,30992789678531565876414272769593866,116242420237,30506011840789780536677421177147919,479948568225676996370371089,30507200398640320596599042828145171,301058541254246842370396694,30506011848043778176238361639555611,2436495720376259463443876254250,101210690095,250275244286140389312664112,479958604479581744309408306,70457359891139638563532955323616924213,110873776706,696975387951878086046353748768250269405763,16795033614405725789922482620338759,309522350067030755425423947,115168023116,3060294170850303987673679401550,3733781910583005487027845075535,30830520495764186410572067213316689,116242682450,3773381483992360453135567295059,1938453072505124126963317885607733932200538,696982703574227489305465605738508566008411,30830530399284500837764636974944861,37635861965243678429792,2535607095586705433272448356961,4248764971648702732978275488354,3783299521304960605267365433956,114097164901,3733780710070000138491606798950,37635771961429442105960,2047375332365407694500056957029573159162473,4129908222390964493305439720043,2436488466673677722497690833516,1257898213499594034883698889327,195868859424670205243167344,3723877189608053071699988222577,101209379442,276871759909884336914338420,3723878398533908688737902826102,309522350535497500080345720,459410555597551108461859450,3763492480676610742045980365435,2416716485631858346873209131646,115169989247,3773381488715303467134850044545,5709671416650001142840271284790201343992959620,3367345621852282965716307153543,25962752021863695313052498836361864,2505857842670381072627387765386,301050571432061101766021803,25962752060549764298616000473764587,102821303107,696982703330828645146361929322973008728903,93547345491900666501897649173048985145458369663838,3783299521305122770042350048104,162182611182995848227488868237893604264,213351479155282403686396023352931914696,2050260844347294320652125508557,250275687008242279992562639,30506011840789780536712618435154896,25962752096817538850997489246409682,111947453413,86177649638,51428197108850900484287787461048100397589094990880858309039101,421299790715706576767285554880906281905386232904147124748901848063]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 98637762851739088160645831452943639211248151886084603169600433492445984822510273461558994683257045768941197350402449400432675055547103657249728610469898004340364112076060391331379461052221294476671794637111340332272172255155157741372987413530990199144166202680193742427991817498633513529858657898027482797868311052784464408865853861837890264634514264367320972615862423055773958932686018423686627638202439815134606339647205307225792230130115602742261433791285365143110878808518213334933070325526751763561495626515927552195864044745614927468002259427017833078033532829199237403243681112693026814867734677418391146997725576789730537581592233165888679669777292274666791484237845660706002205020283362473342116545877988248350088234571726213704866400615568123635690078861811715449505265704273792895581489771090857211480543055700828923009810839200797994259335852559641676032351401091497120152956968490255406841017776304755163210320055568333322658523588154196026956511705910189834737201641809025636042213525501656827456897167979425154173570886451053104090599594959687078521275952373958438676977062595631199176633493136782818888259245594735910569257797247474420176373606922785328159198738387465608859459646458976500157911335651532181220721262239339003780359860928430390456057404704445167135531062253994651065543851886054861029115292316465383715500232212584552208879527024524327828152937629413405930204163174773528573941530763874049650275052361866579497925333881727044126947146609191933606174625256225595172586251863845018392939621360481190051301370286628188891719415184043840056593268289864204344212710408727824032563729613216438094712937957812893006386607978121530969635102595629999886221152395271144671158416184606483637376243467589303068206629667925067779702018202148800446261182302285388063601066694665058447285057005028782829288530117333378519824678292245469900742717273004674135935211080580824142941874634931246961597446666710676570786345903930545163397598469592177473827194894890775401625067267414263960502037767975058066075359990664088075763531274609736897204168883794294133733457827501419521701363445418363884532886103621049089093245287557158547599142290349664619890497848370398752439668103407111615295162272700957010620387023652806750927110908836489892317433157144451440732827258442451756864407148191793694772653283666124781846876563722690507205612355472212012499346002484729779381745348560727915759450605470375589813704476571821320484214456206531465547400268475345126736804655621090718761936002530939132537261310535768197978811299831827461845008167415190507992805807599034495977377403361665648961949635679036899540853912518042010872140424711590196331851890702645916150209799046151484448131941927444242720462470758059374332229422900335133148614403893738302737473678276994362708731210321696008459959362469598977148803519605165215697393873468807605848481641446542653205089878750496373878583503798217819142684512017979457440707237310087260936700702063988103364444624473097911071522394018297591569768872244323721076944720486042235893798090774030503749234712183048778424278657764107501651445452353569266)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [766339855027957267825123480872036522536881961737557012,250275982228220416476812309,250275982228220416477336602,301050571432067701251183644,305885979580635437107123247,113020540052,86176994453,110873253033,86177191082,3179143669062061910572315120811,2505817945167323387350517880096,6277865071855085699090940998743335402350669695947581592866,2476107384224384171163372852515,571742174032912832430850755511723606807844,28558900526089675536221329599468839,2535602258997712979467032630568,461828554846790343225611561,4169536812676645655884194387299,29856974723799011120428926998320486,30551267284843675424104,305886274800611404637607273,6277772277827083831935440340634734248499149906044953990528,1393958760277942824848657805214158786893188,28272572891138884633848003057560095009228703326831217252908681788292240878,6277823167680140147442470262691811760198270221708919477751,6277772277827083831935440340634734248499149906030995346942,37487513221975754446335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2793210358201617984127137575518384753656323422281516735870062127238715100083680460949647960776203715671838226969050136189131516568002959171571423141243271732810737942747205156978093223426227802331419262758506133529942152862919681483626784095240704732341797514557429820352952046117344983462574357316726121858024920285267881089172199942790412667167911539803369106470135847560541400564097000258708477363220253300775279713936843055039368052305541544172641132918113011797527147117503665128785731680675931853640151003280929900290960087440911090409622978469026590110162363171402149012132041427010262696921439841434119187055059436250307611695215766880127795351986274704775592454603031715422655441205397717711395241252454839660363207428400001537416050999756012199027751708392777203287726337516212388002332484293596180249624894537966185973026120608446650668531785835563065429860222863683338212515451225852648453703464608825818468515572831967549423301712173628156008608249511513090382138899593363183380388827605853800444070107741218777723293321788345945838692842099232256867507662774595844850001696147891607622843353811163352816551699988174762863749871941578758072755948231798984183407924430033115104484737348902547734482857629427779236376320609927841076312247464244854190592664910213876467950388732808708706417977859232606380962191330765612338721503724018662603730961583606097816432813817262312831492302830003034734576685874751844905396651011238556100505262643387531056926662478358109534407820668300306471861099040795115488870813744671590372519465828476574242256708368947826663972230769972996543677764478857501162380644444379056885032049548537647043223485823030032936066707573393819140302844908589438436900253368918545195709872454917590395968880164992754710947229419008473741101235856771263005937234602027104264732602017999185531355229517655414304324046449323712228075922491526839031629378270099939542406604093292865859678438267828452129970647649771344908611699170951492814075086946968174393859531289376092830915803625166108001917038487198539969902831108063941512177964282432583760405882307322783785183146514087179513160288129499217700957798145511844923740242887469399227350510080898988706185955501625653895501236016019174846153903441912644552440055872667709559986430838782012904300274578535516793445951562945040009141243695464141406598935912794957706602058878399655816893539129278438500165288311590550450481259155927663130770547390115649161050470802584568901239154549946195187558692294169205814530822598056231001445725183001882801941658725172769185864963772098595379857539574259284053303545397778817626011777714833506510954774775238474517005510134911580304355511087454171411037802108164017624857757911313292143183833506854563406569216232811248645801385034131336340915506544076443598781590571180777827696392063985030916800045201927087973880738564691212053608165856780044009241436506114008091186703225624805240292463050688299020212375440)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [372366714822651027402135079,3733781910583041515824864040496,2466199027616526871086307972658,2416686261748444168401519416884,116241765941,30506011840787714231125196656088630,5397335743342004957008384139956039195459458626,301050128710203334347494982,25962752021863695313052503131985730,388084079850297972158830431,85080896313544063617944993504364599136,67797605706496000835523644320311875499,93546096650169548868170981714647010532056578299873,28272869506508619188043898644645116298174327804259006412381386424196700132,305893801864919384413312998,34831632655246777522152,3050424501049698372594478258154,111949289451,2466271563903663596975080740844,3451289536471458399102577086865235757556700761777381417841513417054195,285340734711801393967175669,696981374102783355927101626065837685217271,83086648750900355681845256572353124345,287123632921345234632269049637967239164,277818063068333778743005307407279200255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2213050493931199481131889514889388309710180826727951366372740259076878626837510862681855629146360114695261564028106510061392857128784514839855958836241338044380234908179164006781128283848415439935782968308027229856414312710877232970801256877594399072470323008424616393148662744338220062522493871399826335479075950738295726086801340198737466828655136192092924882577075366403570973365759319396809302297189335278940876629567882661464452760880083851528919370039482332377723066777775429454060587219883000539383211954647912150984110505175274554129377937922878887709381469399426751306100730374059207797505350778442104440344797688441490863838459807596568272423031116043718963347017800950380142174513245975342991595212934625337770748795124637149144609717587511167945349620375754445241528322500361508201284974789838102665024066207351592026621876034404816755552144691261508589832778516747741165546215925737361714849257818966302444782096987714787185789778763571801949984055480563624939007176063070965789534924785709183367871913202506525144409308752219524076044312324787670949628445581898645104239736934363693575241502287227953506912098179859817504852215980186381703276252167749740360927476268230345059769764076292284914537644477932940708698263457801343122274315874166962547319400966429003329951481335381625767188735121392019042077806012967499257872392226276772601196707100071229087582869823714045214244787166215061346664814163732696277006248070380192402910260542823793287026974203841543783127895138335763575745077113431350402760409415376846733764957508885890050009973230949242874923397904128170850215142787612349725886986167479870452331245175396757880219805247930214183153955976250508418224801112284100671018525695143230308321812586645814638975285615459619203973571734223842032731919942252039648355796393979821648911693787642542066043600940820451346624178905073049788867574585135708205963949911275732384373498180032966904419349980044217182627775446054644666534732886184491993554484103997978334654795799790197450714125943808285880513365203500350687655520884759508517488467454677615745021297867670391412695803245047982984239585106663478874675899328983683768183968253729676912618114811232882480448877110472493704039473845670804277924144426394906553153631423446237413052505146730013663059756653687673004450172808092418684792158693897036888801751603681183265899333328637379718412737146171105231293049628579339512249287799950877171370072800782794541283915392282200297733973375300534713676625340195188539292487059662382416698488123126712094068071347357498654428626081208313007379815405241589282629901877329332461751056406172274160173523335779788678568180199507295140896346340725334093074335566247787389990978112202516129434508553858893611654944728424062278695351547133075034823548807949781825029631693563956557609049579494957196502190545421701762983136893)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [680645824944624516937202231289189549873157,489630011036498777707059209,3723878399124258614864468776972,32470161148251430590478,454574999821002989960435729,29856974723800339718409370964760594,37192743583977506773014,275668146031837441188993048,3783299521304906568672933287961,26043881735241000870702729293338656,85080896283817780883480220993607145505,696981374102783361978372380764608531011620,116241963046,3723878398533872701733869459495,3763492480381354750475570649137,114096773170,23909826915584906827829,28337117550869238257719,302267467254038449236809785,29856974733472189105270564448540730,33649779844097590302780,85080409535713575534448343484636207165,85080409535713575534610490663407589438,35420667275173707651136,36601258895891119216706,23909718829193849739335,2476109802223759500190170060872,2505820363166608626787749042249,2505817944724565500779637086283,166172485690399667443894345174160054350,696982703574168056086794574960264980994127,34684040540910610683985,33059484033738884520019,3773371812585659403318149388376,23909772878986988361817,32321614270791040505947,85080896432399606458278514808098429021,256314707179050564649097311,83086648750900355681845256565642008673,696982703574187872805471228394173193689186,15416493386690639906371913330038886,25962752079892577412450068075026535,2436488466673677744489534003304,37191554706249824999530,102822353004,3793203037191682791817545259117,3773395996563116707419159271534,3763492480676610709047746140271,32026394321216353146993,165508845783011474051887919428822177906,25962752021863695313034906650318963,37486702611429177890933,301050571432061103376734326,470287197922664710911760504,459410703171527897864083578,5709671416650001142840272022768066078206072959,421300192842632296295198979019501359332492561793937084602134206593,421297380676519947170094653075320885927161353546393842354562177154,51428270737485646910580197971085615930441386099900183385380995,51427657670423073676108676315912876234418352538829123608811652,51427510547859457323582781199892774915166605450817220692580485,421297581396640939651289026071973718465012008278284389280338319494,51428246148714055359060889651533024506817006549912205946951815,421299991901772074782119246940337887984057482223909137118590146700,421299188261110444345563167567505828488981146239416836338226731150,3763492480381408751883483224208,34535439789602838222994,31583672463447323908243,309522645737445879256586389,36750039967126250625174,257528946796050270118320279,421299992245051074109201304548978974311120698459153005106261563544,2476107384224474260748643506329,406215605132538870822869146,340930363831955191593769115,360275538129070279925766300,442483380261475680100227229,336094070185633119124134046,319167042423459685991585951,423138205676134613663029408,308303831273901288814712994,257528946796050270118647971,308303240906033340366493860,279289906697023172663089317,1257898213499540007081870235814,1257898213499503969488221247655,3763491271455336935668464654504,3723878398533908715125376587945,3763492480381408787059264886954,3783298311641415378067088447659,35049271596843900279592537636477100,84415795567524424396280674722102876333,696981374102595161235098419262847787505838,493256788495342665231177903,493257378863210619048630448,483583611051007752809289905,488421675800973269150013618,4090301396164705704361229621428,4209143638755366494641562392758,4248752881947676631531862563000,113023031481,4169524719433412293938318612667,116242487484,475112864947218479671548094,475123491568991181428037824,106580187329,484794898125908214825687235,489619974782594029768022213,109798791366,109799184583,51427755750139150773038903741285802671324566602346093241342152,51427755750139150773038903741285802671324566602339494829398217,51427755750139150773038903741285802671324566602339491071301834,51427755750139150773038903741285802671324566710436882344745163,51427755750139150773038903741285802671324566602339467447867596,51427755750139150773038903741285802671324566602339493218785485,51427755750139150773038903741285802671324861966428452754462926,51427755750139150773038903741285802671324566602339467447736527,51427755750139150773038903741285802671324566602339476575787216,421296175203237601796062078840267762274665088483166926089533954258,421296175105139926056273213773920288352293633971397560682501544147,421300192695467821194876264147899929787601075618050338808227338452,421299790960956756447307378657376844496950445067301893109481642198,30255578934535570725079,34682797512225863112920,37783417951811477477594,32470161148247404026076,1198451700629332496592531134688,2505892906980683546669371758817,19797969280834683930489893802907876,35420883269812655397094,295012731564574964215748839,2080038451905889861829583647234448985889001,421294165647857081599174139317498977854784379754292708970558036205,305893801810869576514279662,51427657670423073676108676315912876234418352718984108651747570,2416750342639167902335458449652,421294166138267627663225431268437735331733333043814399946951923958,302264220284781501363099895,3819512132756707577,2416735833167861145145346496762,2416739461273719756116578146555,3733781919733761615448401385724,51427755750134034982068582079915628341291422383385746706176253,26043881732822558899625518589286654,459424427603199320989243647,167502525477800362327216208234809530626,460619628919076135833966851,302267467019816075650636039,99064256776,2416739461273719753907621894411,2476109802223759500195002423564,2436525944407211570107343935757,264782796933714012697237775,166172485670591416561271010844742588688,308303831273901288814614801,34978161647371867461906,2436488466673677744489534298387,290175256731989884867221783,28337333651061303843096,166173297343346817027320409715485776153,160190797717480926928280161294508759325,696981374102783355927101626065837685741854,16950613574683404086865992612748328347095570719,277154422952952319775224271699651991843,250569863037254002317148130494045100324,309522645611320888086337829,85080409565402373451361176314947868980,277153449228916991009379161167478528311,10304702164988674459872449950357820,2416745504574418062178744146237,460609592719251970575702334,24989077562165678022353925388540223,51427510547860553449810779377081427678791142663081962641987904,3451241804987245212460434638513710492191826266751694973573805469243715,309522349868830605951539525,277153449228916991009307096971806906698,34535493832798366832971,36306615475246240864589,51427829339858858878922329811173063599658352238951231636543823,37783490024808610928977,10304672454427731070294098092792146,658865095573719212305854200108931993082198,309522350535433726526888279,95841589592,631635859755516942798992979050554796415322,307100218566825491315857756,37783526057994817870173,26043881727984345999176293940336995,2535591377779136125314677610852,2832520458062155433599218325864,26043881727981984815934859117730169,1125473186273193690495435806302118689965776031868656001,380168002392596665094567311982422365111180523290696072,2436553755900015493231129434505,213351398025643981552613971003437980075,3763492480381354743863736441260,85080734133499023252970383310096603566,51427510547859456342328213728123850651333455177480456231098799,2535609513438380746312258525616,696982703249649489134464017534816590240177,37045314008291889781171,2436495720228595432264582240692,2238421686427551918456736684469,295012731672674566862412214,32911838036754411624890,295010370201160965587343803,85080409585200949090504828480282991044,28272572909241845269530367239172897923640357522668127874709975999333177824,421294165647857081599174139314175339928142627325242142780460276195,6277841126611947459144749720847054677828198676767593372133,277154422952952319775224271699652516332,421298585732918601519229996120510342803380182223207577599981558257,307092986488422860904208885,696982703574217583366856150860193460918774,5149975180686781270294062292190067153597023290262851061279292757318143]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 52126916464842117796256822054880034049294734033702876926683596596579965797113668870865590757269816117542643995414360553486678108419899434108298058670419753111471224907777944245769175789694047960514051358013719475686763848942245866150191704778245752808942022775909871943632693256755347963676493892082763163035793615892127368984303926162280661800641276543883044041280058788075854403493857542760240756251485855398286850311675978816601502852122530363251837756756070352609733539875860919247802101157017990474761275159547669632511511354903005898561347926959758289848042797765651888352493482744765296859412166981463190545590148303294910959476154561032984107431766281397767591864828654762913654672479900677662681352756538828582050913359385194167198964601998927632061272237930073521174544579486399913200626328776694821957886532653852915705906156781597929046723150171507905712312051258453709290823146656123373215098630204663571681864776557720833064827805972829484468407892413410872165789054774739526896433597212311830418255791576551401570162485805207330358337609312029111649895431518181476282969856092402470523730190166745363461803648849502343574333836832458958623805454861375804252316932578543736614785551343523519706829237723195978198426879363088746824444777584840608851442846499757738909776840206371886430258884674041071750262356912604007021054537279483333692917633285157688720149444889253889216300130849003118354114212957956548811229594976550081203899426197449072595492659421678964687546737977893036405145445440009838103482579116972742233290952988979380335921847317689958550113321272782357928285180604150936061475282042711474212754047664074241573192519151470109927486875661103040843737465117195049138716068502742135194296297462685654565939210146716903027131554067647130604750780926719117406071768270649460191748528525359199397979109245447464668604435027494661123040530081334266993087786865495442745472038786897724634563552255693259445991256771980790470759473345677814547394562781207682451346110653748770108524327322844178243098569510268130636299116176999400999956125130969540962795935519880151148962025414805116972518925712600330508349157858619237007671528152464201634116467677805638760232013469257291383918593358738089377041316737485990467752021434138322647156414872762685019698534852112138741628910945224038875071057942373805351203486128769105361184914775463605292868162923715487966126215920993790849306161578129404047718607108639672608857798201699261273583182535392854221698264907412600238265264554759709016451832257887409059883628756108029660712644015520518573465130486023240771222324142974553483965071847783179476686782581459374829717641189409720039450657667543342648753493199617253225242896626071934211324459770452700884135945108253124791248556894550330784357637985754992842001780408159947769359158745079679633617361349198166503220385901051730423678168667957090141909655792267864803464322099973110661894933690694254903905374314287360719373400521458587372595930424724333106286122541843300262678514591896132961003194379434605213517741066214871687212814076320435926423606869310395821146120002077294312774530804618085133664183007179871159126106599711820078374883984985786927815071035323030504696502827978268869632849377638834222477403499573831495512643720291981180176415587545832058572236673741718867676418081905074357767957037015752872064153903162515029817622684910665617718106112667191053534360448094871442122033348995626348463584505998052596733655679652359185652234546828775048865081693680503212468020408870040381748688084483058459378305750160834053197764073383632565012643923534070482122388147521780572789600865312688955776879662725701237883472134400828549619480545933861144589679544041121829981729851104143765916287684513124366514068972505900)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2357267556533577324573147830796,25962752021863400093072131648690701,309522645611320887280114190,2179001774795568621825156585999,2476107384224474260751596362257,295010370201167567220513298,696978714185953157066639443543868482525715,25962752060549764262578405214034455,696981374102832883207163850541287111137818,252563705030938630862013134181615442459,307102727702416443856525852,1862087914484796323682153470493,168822178809387606603971444087015479839,10142403264407387126731452154550816,264782796933714012697172519,285340734711810198651148840,85080734113695610434880810926969330219,2436561009897618968197820127789,461828554846816746537982511,30992789678531565876414268742539824,29856974740725743986936139279145521,502932032605588156948683315,304684728399065841694841397,691536856231969060364920366684918390987320,307098446706524521676905018,307090477604956506113710652,1881891329073827381334726351421,2466206281171444558862161222206,2515686400138556622119386913345,305895130084535885419649603,421294165647857081599174150209193175316385042328087760909312105028,421299992220591016236723022057457746763903729897596457923103857222,102820190791,4143813095423580744,461828407020607583086942793,3763492480676610735434146159178,3050356800613450082206221507147,3050424501049698372593137064525,51427510547859457189778310008709036065952295814927051656698446,4050661917871631396599383661136,3050424501049698372587767831121,18243686561005654557808087485114705637470837334,1065681701128784267321395332142932783121537472054205021,388084079850297963568536158,696981372966780223431342817348940668377698,28042366043833304848996,309521759915285021760068198,3763488853161210035830299433576,85080571794990405781694210867874372205,421299188530856600493811356660640403689003717774973801112066759279,94767127152,455773889440793453876877937,23204334450932379557535878146890356,51428197189672306939335715064597883997498109078630607328025206,2416716488878863553430177356408,658865096222845462188230499495441822292601,3451292827280049097917650396320658156367567995263529283779538202303099,257528946742000473762339453,274454203490631046095018623,3763492480676610709049088318081,10304702164983951444838244588395140,309522350535433719815772805,3723877189608053051911195859591,2227012519653604516969650643044061765900936,421299188334670230307125832768706485792195987053116314203039636105,309521760167585557207358090,30506011840789780536712617361971856,2386991415807583766335438625426,28272882986479139665386392355144173472412095707123834629865207452229081749,24989127097901136677734560738089622,231611126141432219679491706521951936788513101159890008680874685652617269779095,19797493857452180447155474391046811,85080896432393560500852723380489984668,3763491271455481086042254514847,2386996251510862224852137548449,3050435381382074904257051630243,36749337333015270103735,309522350535497504375315134,421299992220591012581541659258758069867599520066133337927375559361,51427510455060678906149186928162248023875364565635279348832967,305895129976429699126926024,28272896438472467915986041778464861885209239627698964862593172481475254986,421294165647857081599174139314175339908333168402206884963638745804,305885979526585640750291661,308303093296051953671117518,44214974365898902536844484252674918008472383724240,2297829508800906652854201260753,309522645521213711166446290,64481527938966921497869624522338571712732813491945415402265316,309521760131583148199025383,17039446328262478808116511819330506884757199592,3050406367162404153156858977001,671437375683057604647930438034640251926948766224063353494144981743,3050387024349290319090063022832,170161873994442462489674380258166643443,3050387024349290319090063153909,308312390563162490262493944,34536394557122156010233,166173459731331928607828339608989145852,1938474340153056681988588876679491552418558,28558890586300848794977315641629439,3451291182378069038348045918832059246209476188478542565975714656852737,388084079850313365321620227,20284737157021664447071434536983300,165508358440621090247257474014368930565,37488107906052837645070,25680714304861597834000,51428123576009549464119012657892405940118603595523678054816530,35049241881443712377145271124761363,305893063778893483495562005,4413800345921788698,231611678348548056110774485639898804103295989412178111810274258885208358427422,170161387176995477069626962895728024354,36158356792969037355812,3451282953047354517913404757461135512447448272701575981778851746716455,309521760131528181208062760,3723878398533872664338930375466,213351479115658648808232851994165287724,264782501767774641478081326,421299991999890702610540548359980743841586876413148900803413973808,2436545286334863663240038783793,2069166696128345225447508863867476994956082,307104349142302925967629107,205376111180557190199366586613709806396,2525695103493445145635467238205,33832128924828120125821589575047998,30830530399283172329856187434965824,3644650234838800546445638769474,19797899940475415060339222150617927,421297380676519944976414927607524127234541975693307950269365394249,696981374021623979145520266242244528085839,36601078573765005843281,34481304688683962324103680413309778,2476177510334736138526879456083,1822468997524277513199124159317,1822468997524277513190264511319,3723878398533818590357076351834,3723878398533872664346716019548,205375867702510262222590531748359707489,2238421686427551925053806451562,308303831273901288814713709,20284826335851861729320266833140591,6277865077701850473751302712744890574857252520519068457850,2436492093451190638171267570560,231612009659331003219742959276647082095991713059793689705894494672714187185092,36602663981589582617543,924931777783629687219590047155542843048823326352022490,1350399953906351003008143738521060515814385,51427510538870490343513086564734638035543003724128909956389876,421300393709842915991400952000398620940575924446718469949728660469,213351479155282402505389974711704525818,84416120135610193865369177693877607420,362693684952237913229597694,3367464096582533135183515360255]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5974797990729433612171992510768381930027205068900189249720405878457868637608633445890660407427206039888291147026370590779598563062436434272301552666529600845483467040254792840217944976314540782769429278399923300668303220112461704559168527831008392963451809376239488731111119016402691213961295854072716447812002080900269928169780086453697864917207229922884068528654724126140409276812340120791884511553300267433933988601316568059231643427139536849010721234085502995079350773206661254311966389203891126689684781486565234659373194784835840385737436795687948216751867951634610711265593840025266624943346735792280814455916369012375785134850647132735588470814195872554718444128738614664407829722992474020431168328801399284197704530195832545105992949822964467589969087518501865736939421246621906343739738406831655463304045223352593721264746892351474864282064819445091585794340349243751711950404963758649014166725690099740493599291754505584215288813243922842273409635864715888529546937829621457211007476912904891761385641472426851777836463048841484283777532255518786865378810379681802052824384076604606861528841127722524975099073885319915357205987117956299142058325546848210311810713577883333301598109781900150129189617164821379558608637761861566912009961700791828813397305434280898699957023465682296543390072558547447111554435516969424012665185710024406655096437374867953539824783812296220200894947727849608786311011888756454981302750985005975864991271084746346983063488589959858121929481737852702495451531345914822428058076718276332830992144482944201934295995724320576074077473160449375832364509813084527169253785740520478687481994338306468049957914228422183553195501456938461336822563467754946708815282495182158566398572655927859814887178697822448766077906432786396894996534063328992298304220986694326778842848646118150092601089754447552148767927885077030884977914956635950815345245266810966428853497056932753135215247666295216952438707078129383148553217889403044507773577779536312001714807999297660100325284975600922401674123512226082870056479882853506677244148100281595372226484856779092728491071730697843129400414612887744182417407009608953086873476399168869709215042289193375960031773131489304285798406774926340427400118105171880990005049116716380776634796070104116591221310105272947677711720939666228361092214106670909996501111605957617652528436782282101144122423568075727151399672421910776165950470255581429432728751520747475850837271298647121004630973389332540260652810385879785560473625163406307108020386544951240621998155745053040855950679621638518930611878274816767575031883540464017897048404555807777408305001288356068899205516999046751029171713195748667109009550193957481083819179126344302586059815085343956739517352268731630531216562295403023889292475431674586894848984909664929547939230916672626759693355978380964149117928485492664934905242560986043959308262975282070821646151245604254201767865089663626871686414258848012878548757547747090157503479878547023926558159361507080430230274756842953648731400933026775856006939380612130240704715355714542536426127788257485503601242538626774122006289667180242850828772694285658972002306084718231921951206808012021678720103357154364766448270860412846385567010815853026896603780456534835990668948110883500608660968920325926877050068114522343834588453670578722458973128200241953971559947937415892756934747958316648440334746176592400528455419034037480851000534299892356593616771943457237629783262777)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1862084288150113378559626222593,2525624985795889471744608476164,37487243005998113790982,35422018535405181606921,3050406367162404153155515980811,308303831273912289031691283,37192671700111676972054,51427902914610595914390976643038451258600173120173541969796119,2436495720228595432264582241304,6277865080990229157745834278703177820363048720370144549927,304682365846738904432778281,308303831273912289031167019,549954795844384059348931729188500370234415,6277865077701850473751302712754796513023174791976610864196,37193104116061560675407,6277772283673090381259052013449472368667538910176574086254,766340951154103595575713947576056282742054136613084278,37488324131611509562494,421295974385021926365056685133718207410059173269974567475568090239,307095495119485308169362561,6277853099233538879863043890418336575364876885056348920962,37634727005357800135811,3927605124642086020,35421856179289668885639,37783417958408547638408,37340443892473248226441,309522349994931395518700682,3451278015931227928228014971150373746423652207030660942694769917074571,276876482798848542256012428,297430878387744801109089421,459410555597586292834475150,51428221658717319253005069296814395554919198893044595416276113,291385954105702490733386900,309522645611327484350405781,459410555597559907776634006,279289021235282238562311319,421299188530829658075521316230597360564936866260108804473035857052,454574999820965605759786141,411053227052551430178741408,2337507670653596717376547757217,1238086335987229865071686884514,20771713134082639362441843951475875,3723869935610413561351290264741,2268167311384726566704895466663,1238086335986941628096317267114,9817805478959668766838805465537707,10304553583165017636569135665093804,10304702164990592434862950156377261,33832327020622881016240913838644399,10385792185693475230774514389130416,33832128924828120053757393903426737,20608176124192823071773857920720050,10385831800987052239343518724791475,421297581175850821863811624190528260535106764469855400580785544374,25070296340730316931745904729922743,10142205168611741242949953351457976,80427868161551126159978609706995719353,84415876746671973370733302711711669434,80427868112026271033429461185101339836,84416120006802767036113277992681086141,236630168396478300087043061359214992574,299849172784728667197676735,3179183572322485750752964517056,691534197289090749127813928426111381806274,37045548195469024042180,305886274800611404637084869,6866412216730419910959883594036433905282833476157209451721,2268132247370401051651385433291,2773168248785530329362929556684,19797493857452180447151076344536274,696981374102595161235098419262841076456664,696982703573979861394791368157268372233433,9317956058758073430759218042018397655946250032988809207008,2505820363166608626788286242017,421299991901787042752297631911634684931667865080555560783291260131,421299991582917211080020373623733924537698816769926723816723324132,3169350170737839209475057130725,421299992220591012581541670148458749903602531309451975830306987238,6277859094679522650368810625575146472161997704949627526377,2535607095586705494857716997354,3451241804987245212460434549294397474253051721267285731491240526224620,1881890118967272017599482240237,307102579389785553017806065,37488324114002409987318,307103760846235939496828151,461847149182795861154798841,696982703574088819461061451322748981091578,10304702164991035156725125017771259,19797890041790804217986280237178110,1267796893830737750308275657983,2476181137111960740250951163136,2476177510334213595615309438209,34536502762275232357634,28336937351888429030660,421296175105139918748051376047139563423384182357237212173131226374,1851340786573205404646491160354512563903752,1897358345350612743613994227243043425452620674259555072747199502073869938311208203,31288920899224704032013,51427731230210131008168173780847355912051992994987793622408462,1238086333625308026694462643481,20771663609229431508787187087219995,37783489987422799666462,51428221658717320546470069548012014078809654000248870151822627,309522350535486500937538853,3763492480381246611295070231846,3763488851832612105955277446439,28337441763843861028137,10304702164988674333771660383984938,2505885649293406934004113481003,3733781917667456036819493723436,309522645737445878182714670,308303683645916503826177327,25962752096817538851017276697386288,309522645737434879845342513,4107678716832423219,51427755750134034982068582079915628342501824050617061748415796,3451241804987245212460434549272618072974188596328587099723402751253813,36601799402618561011001,32322569069099636366650,3819448340680711484,37488252021223999970625,22433835080338885352771,3451241804987245212460434549288951626586403548512994949108394471365958,421294165647857081599174139315505135861107006387766942539955051847,3179184777706134175465432161608,307103760629918017554521418,37487243104964090764625,270825949751560991858007379,23319422911065019686229,163512407106055497606972960848680131926,2832519253416520878227651763544,309522645665377289028509017,421299188653489168470987001342777770727842949871871345303062224220,85080734143406172115689785660422921569,85080896432393562271902303833058975076,421299188334670221171625534964723561892131642688838874974249196901,2466199027616526871087112985958,1862087914484796323682153569639,421300193063314645142987772315925435083147237370149297322951351712,28272909954654937472541528162504688861767163940615241236732728520618712490,20203538193964857784067041200119239,15543241092695361046645701375467648515465695778652956909173011817378486737332168203775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 224261559620732887357673456662317453320486368833538258793604966580839034195108480283758701294617059531928636808267637969529419923161355034713218656771446939473248014489104372234184347222813745211077439031785739285233948406668181673514825125335998226368399256033096469512023374401884333180814284341070956129935883279652532236024378586739844399897112823837989221990436065718436488822831603553923954289552511507777702061909776902822262647465950535017175426578719038392800938837273382589305608269024480235087038868410541111774671593799273766887526573149027347417547945450967073778488798622549953338504942772849820679280779463754910830851097201496725021161759128783836665507261227568915220125166134323551362316381754460224568466590387387923552475575666856184551597090009159390457086325505056029422975279330916314477922873992082386216459199939441232134892794447988925584055632819516349642537418891116366517123682521230371204403211695394716382384826924082166037887274160624934806303427387481368662464502535253680491642143894252251620121570118391995278331522157178982974083099598677341818849465215507583769340443916444074766783215220304282493886809686638280173030736622228440451186408584953923681273761155650377303259002674333880833321317621082442692487046852372490062792655502258922889363251613042289864795223971485289595581114149320051518793875537345587510343357717174259063086636021093945282446674697226134871751618214423292078463808125128422058606158064442774696070881680625215186866508650081787374019050740033634437140408349020109526697180719986844857722737371821168520323101261655982956815000325215054897111912487599585636484786236540169813912461422432983163758442570231739830587203637390160523646589900184321229581856511120668437070405885629430961334863224226543149407265147355561360539747473121745398053235949520363798417224703984349172541082050387330240249425324949794093370832294652881318770610835122622424350157774465955024960920855695438472341444551495238230467790339661142181581649113748663747073740765697519038596081375866595049825501865055653067815626410157410478021004430949583585178858078572422095405789571226340442039715871227616756900249544349695403911467071029302359792768793101840485412031154417241775789656204056097043631149115332615583552861377469275274739243090692361203045048889877182853267901215927808206717244565707633383577987329014209774566349893748438910335705796811266315039141159776626182968599746601183228192825430760810385391701750586809949615553625229038676317480483712894503112975382313163552754076432722898191952688063362889935814806611400598238260033949627712889544356056149495809837338991400244045968159754879842290697330309448451559956096473626562153832131328812154502823275414369113074209474730343555839551830129971348287302869012245274357848459630813592509729181859729337649488504080902861246061775331487254037105542531730930787406797831788752084162723316559080280042891953569900136263821439470618467000426065883347828027698804436731910322632091453647886006007224022951691559499889959001848202061800645731389152430832342700497894446307895655121728902600118958609397051675369466234883151736173868838472243203276158415462868773193864068736773762349115444449840524363827688686673109851582420434177561351220078203920865442143488534220091807731420182556375394895106008019244039099472908346394653383259738987696544411583665693859831988457919568627130693843082488500283467018659888104690)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3451292827882920583728137269030411680825670981052192448304907717877315,225993748123297664182642430146966756932,85080896283817784868445319669868371550,3496097430124663032834954894943,3793203037191682791815397776992,2535609513438434796092506742379,6277865080990229157745834278713087386634811586202459086454,6277847114385226039623535071254608030916817328466382200491,301050276284162521898819247,51427510455060678906149186927999919422403508390997549830741680,4238861446611476676781947231921,28272990841080372240368780167491658624570102862267554499367396449076027064,421300393709887825013802069855763905127426244014843751062213926586,77050191547,85080734143383198392956350007671037628,3842681952546502449131768651453,151133585647605209121988308,309521760167611957567561431,2505892906980809632061210926808,305895130102515090966093529,3773371812585605353525551177444,460616676341022876380798757,10324027474848199497684398499397345489719334343210611547951,309522350535468915193946001,6277772272346274280535789419921859118498918347501759471602,421299991999890702610674352831171927580436090722784790945068326900,51428221706609633209380231191541852132511725613910221365026809,686239883402257224650786849900899776440163768316952893633367220223]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 20614090750367143151164318600446705882467112383688967705497672730389512294695480714770593343244676287352476789641780562966019190101429577571534517715271400360384064899643409287421754287887819770454690585590954309030073960129536784263782979702468404991689503147075113205885081311054790361667504243893753227782515267423243839115496463613583859164467929924365126959455874266226009164465335109915811800868216205009948329203021207966138222087693994252586980317676491457202704351173626451358924795346714701745047434311272544506046507607507416602516767040650337111750318682853919490220262191212562992026544015677088929472967769771993882747991760214194210922970044763748536979331034908394695758799004294285441979186943926299901398307131600145442357860692289876330635381569969585292793957358839737547338981724037413896322051517975900849490672174613968039448248597255599002426833209089380995536372534431402634134560450648643579964663400539979016013752300316322482824061323403146564656627130401547082600472289593563509215260614531027686963519387968366302980122465896621412123152891773032472593043173861545397325652189072964113553572310877000600906195379500687333608071885197184611589665247080624140330541776090773751435201200390591360841434196740652142339752069935166264300746101130444881904494519108063700547464128135044011351966827731801850514879985594184559220344960924118406832788635972018982421291505184177168897962719023889238252573166510634079093099527123686543389406938897728099317291274028252125137753304429434737340113164070777750398523078794784529793417779674513782224938674280310690824760956523810065619697830822752144466590027393815143301279074760138657871030199585676307931548619690798464400032105722812981610421099301890496738789191738702878503189719136231931889476156071691923628847299685358381869850990901746356267297965509372556005836339615161468221813291028863411108991130198425081514186777706150163427149652891905264084057495727335254960375696148029770293619991047025934482208295701397965264517709584118338074977086506129046268858880410467603982043568971566616172911810246172898389730360824116711875882540920090302453777572754013411190767257181561965470568247019919836695469785541836378525298061593651671568148345553043072997617890937478055254104963780546119890782781794462018556721908726839009266988845403152238838509373828809676311415971591710980155916601122251929287849144912674780122253055834936884531175454230446041464714718374130471468380957564589975708107410521356631253363501890973237899735197287976859015559202082813215136447667500076512111027677816052820590381319045040377793316652102254034625520677930516847263958426917891363119908153346598627041334871367473320724340211954662302911006024896811401042840241559327684575980875396275122453565236851355191814627252351646439256684325611024168228985372119072212763422084691530227360268589400998876166319212317226736780860573147501438688970456900438750849)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421297581175850821863811618744681161804306433182957874612213817376,257528946796050270118649998,309522350427345129734840464,162184639830051325739460424228714717329,93546096568499122269984922109870003439466954727587,28558900526089675518206931089727656,51428221706615113840520222077485115950634707039322916418658475,461828554846766162560098477,3723878398533872686337485447346,231608917191609609588359440534199791366322675700540420460697371175299250790582,257529536695491077269889208,84415795567535306647334745246839349435,231608916922003560697658407547306139092134943751396568162005571356181018058941,646734718537689035245809037931966748328113936709443809276437078206,640152700308404211077189161201737346308182993246909489823042642111,659898754996258683583048791392425552367975823634512448183225950400,666480773225543507751668668122654954387906767097046767636620386497,671417286897507125878133575670327005902854983696967553473645551810,651671232209652653372273945479638799843062153309364595113462243523,659898754996258683583048791392425552367975832637532494430205288644,640152700308404211077189161201737346308183002249929536070021980357,673062791454828331920288544852884356407837710559581087090014822599,653316736766973859414428914662196150348044880171978128729831514312,127328348626174243326975206936975288358504714520523852867203302549227656057334433579213002,3031252380863288889958144851745971658797485981654923535226640201014251065897590987,231608916922003560697658407547306139092137602531906696487881384211974298149068,231608916922003560697658407547306139092137603505581211801061854373078867583186,37340209683285479629013,28558900526089675608294316799992023,1897340247425053169235217674627531891442905588774532703430143832959495337068929241,56377825827973983314138,3723877189607782855722345996507,2525699939344351599937371054306,28558900526089675608296524681814244,1897340247425053169235217674627531891442872915685701172763591605277985211802656999,3179183572322215534766731337963,1257883702847407272653900194029,85080896283817785163665322033730822382,1897340247425053169235217674627531891442905596750874273424367309471790745954492655,19960198792695831695346800077250800,15543011306906035562374903190548741254699167409860122102930003318444053150645772034289,301049538324314384410583282,2466271563903627561578576093427,31732093114755835896052,411052931922660649335398645,4040782583748739252703300100343,159656301898848418167440076558320038413501124420868475360869427843180042493085213960380671,51428270743479266195710000368108838223126225510529835151565061,51427510547860553583615250568265166528005452298972131677872390,231608916922003560697658407547306139092137603018833096710953371536590285709576,25962752060549764262578406019604758,33059303885337755951385,696981374021653717518250292483452143018268,475120244689819433395429661,304685907621590061551493407,304675872592813963555414305,10304702135968403554446448228344102,307103759260823717947416872,28558900523671824005078462306885929,301050276284162521898295594,299844891680750355571581228,2456268906358843221427883909422,30992789678531565876379096182628655,3451241804987245212460434638513710492191826266751694937397675234337073,252571494337902819915676777259990655283,257528208818152546530599228,3783299521305122723869572931902,696982703574217560394166525173456816283980,1043073831945619401334580895227701562232864638695803496634819999047112491856870659165981450581,3763492480381156550302202995033,2436487257452710224681006768477,231610794790196187528168640545308077419903132313691875248073744392471254049121,8544860831298514135732886693705331197811700724885160870781094468361235138354612200424385964613986,127328348626174243326975206936975288358505081011133802991823462605911146591119988407345518,20690157563291028143301923238977903,6277847112922297143710890451699837709508937976843284685169,3451282953449089046941104512024498152071177094903362177158416430440819,231612340970125470067287530006705886403103118142641704409696385443702938968436,153191099825521191819420107332411367492195194638952475424783937375749581696363167758885237,35126762546024131371382,309522645737428272843039095,2535609508272229435203701121400,287751354254497071139168633,766340952269315082732645785974509011274786219939504506,305890112173789270858408315,301049538324314384413434236,454574852247034997724979581,308303093242002159461671294,1257880076069948437562737533311,51428270716539041139380134151130774690024187641430230699516288,3723869934872273547237672100225,3169280050826692272139925954946,10304672454427731124352693495112067,10385851615280202633383372511420804,10304702149267915897954249730957701,370025925398350694574968853972896931005552487994837230304006482029881596256646,10304702158946406058651975116923271,10142413171556249846133802480869768,8276074915343750101992632363327881,85080896432375420562882314982115385738,84415795567515961472821514555293180299,2290135965674087084257237457939359371845359368974587617981645615356046941922468238,187012236975507697517784494359275486874779837308539658541321699804821659110302866215215503,3451287890364691663082584131906138093709822193679118790549571667534317,51428123549067131174089472315448138711799673250995549729366511,10304702135972683325216325318255089,18700085427920067360769056070850997008324608698794523408780699905779212640075749990899,19489294665386769795830087470498051564148086477154137609319396251914228339283111125495,7850782543742163672717024169863427083123499513,81853548186593037870064481060550849173017295069690,221259253493999756571615739,37487819466751491219965,307095495623888467509518847]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 120374686258683188710864176007899100706866948682194306924101708208048606031508438726693505391261633844970311630470021019894346573780467310141373475977131783572829697723680137899403434268765345611056277454996785619985363409076165094351234265870457082466693446346091456262203165234132772438306331184687584317908118607939252008516971854579148013333917644433608144168254168767510193981577857521549530548182161832347414542881089457989541858892436971709620432016808142989402653381224565355294063118670622989364904776943904007823824736140631244274835737212128860753625135018724250889622702234965814999541352860137923281163002936081443709851409358043524146038594814643743012190537543157255756672006671190685223769978675387817709966071318561870419005923680152057934331438433222940751228392552307460068814078954475317908774044317705923308639016293772858451998078433241932491274666518537353901381772864265487210400388247252672702293914715481679989785597893456891995470788208068322038784416662132055723816038460484417025009334974343319366723533676536380164541219815174525176482007161837604295282099583752541390113597175881931120975608035544919337243535239466471354326380512364060939253783147880272044518720706407006087127853588869323842085905031916945832991683018764272872531529121799266148459352686436026163096220473130824131267927579485016505550861930628569982297016647132605792391674307007260476170368587625127654092458364925749755983713642729668616253813817922398966866464981528457310169138404428435616633124027619683382601011881989555964568627666703642738327770656272230759861356259538136536467290372708048375049272009078369660912905033641663573341219164517951643463950483723109271157933121471537481541840501407614133691388395391478365442723002588294838631104695582451203924552155095259802906041389500823998769772190960444339218000224021144651362267654009359464769282888626637762734772029964806113591930675334098397661737818411526592312151702405607217282357703140371964925084570244782761216489332876265400821946925716163397519247864301542576798906013168019678713506632269664674830676039900550245656080724036284689810372360886365986503677649145284846240335531296575211855852430614687325821303250108902204663510772958030018460442181728890539752892815370385820133355212477261748928158746774562930948536011853073304935025132887442934488512302066634903052431558736632787536475349537954836191162198159165525819550734594560986402073518377158471935193893765673166925405523469852995633585051010299305108560167431215832629967672515822237227554572667910434113146258888014337416824558240260671431567656942925433176423256166177536122520431091100624724297635807671023998227738039112590293411730899685324203360428403817945320120754807557575205094305858817510129493150543060600651476582984975412305213804191340433580431124582823948097476567762383280410648858054154274389935159500696139595925493725509287276438671420473692255941849990244657802819265019605310429425737396766935470379913208968188507693109324362507331381446920901050604085628903785771972092721896261062048586476680702836792212749150094419211417184625387958800651717530340305674748393500250666903954214300951058903074439809827024030090963487693265292466709240994880239907348137270504721304965038784369169719722781914110752797112899508455240661656089902782666032157253724271723402802261260085318115591325058468621)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4468072241212072449,309522645611318701143826947,217632328136715380398170629,37488252021224001937928,33060024428309432410634,19797979183146072394007623774642703,307103759981399656179081746,290170533644843099149214228,110348280337824833009084591246181799307020939502103,5709671415985387303434368606771769558005457435,3179097725453571856390997418524,51427755750134034982079471780595664346721993116811999816622623,37192960000873484821025,309522350535431527503634978,276871759891869938404860451,307103760846235939498664486,51428270698574627496688200265075696076488813201807324376113703,3723878398533872721526152503849,276868955662447781113242155,51427829309925112335704104941943105886165675665906317567369772,2178967920445292723934438007347,421300192842632297391325207017678547985256186331149349344083616308,2416686261896018120990121894453,259947093583189105867465270,2456305175609279303395256869431,166173459780896683451999504693614682680,30911660040108546434440618560201274,2416686261896018120986900144699,4209285085732682627055917474365,276871612227832159625388606,421294165647857081599174150209193175316385042328087760910654284351,37488107835667181904453,81756933848534357692519516704634184267,299849024472060377393963600,2535609513438434789498658202193,2109677132153243812815138103891,270827721035500162018746977,2466203863467469367382590530277,2386991415660262021921964729062,307103759981456849305903852,3451282953449383268122363952416763563891502703903560598890923190297343,307095495623939045312996097,1881894954818214500703236727555,307103759765284067192120070,19797929666752245684287226529293065,231612341010570328590357984693866256875536615578759886856740665898526592901907,162181394238419629127263431402813661974,29856974723800339592255804840256286,1731607908232939347571505810354908412182106639330833983955570876511636698252047045572637696800,5709682303027043301730011855023843929941484323,168167626293120457705171025875998679844,6277772272346274280535789419921861537090156730761495192363,309522350517465499452089132,3451269784992569932708344825368807509816787073488472592352669204914990,270830672514492581113635633,309522645340992756230628147,2525624985795799393156065108789,307093872112330767941444407,3819448341754454841,1043073831945619401334580895227701964090056167753990825455520180072983969502300438483256484668,309522350535479910310224701,307100218206544118195168063,309522350427382513131168576,290168910637725959495099202,305885979580635437106602819,37192959791947214529349,304677643984518454491652935,2535609513290716609567498675016,296214868243694371239961417,18422615200298553850285640030299149463544996682,3451292825471900447279904049286616933431308977512077690442464695329614,309522350373271147880817488,32912919032622482006865,11374741344233143026665970424520516869722547027,84416119897888222538150001747999335254,6277859085543710158467596376285987321299434998242676745050,2436495720228649482057180980059,245252951014500257569193465950643168096,6277865071854416654956248739722219967390018378572081046370,309522645683385077314593636,85080734143383199721626390246577939302,186110094350560027158496717833534415724,2476164204180808097877741511533,1350402616338675437877422097699664854393713,232137076788919857973076851,1747775317240073450998956097206428638159736,231612340943155649166804756144928471393217419370616921064746203454254737695690,2525624985795889471744608478158,256320610803686895212602323,51428270719528542738665722639880468288707161752107838562804718,163512407106055497607063043837954630647,10973240797101630572086985925557503430237103099,1043089252244594669640917919320943165079874602229230592318920532185157384982356969348037780479]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 15835671639231808092734325083031125211222993723992792834255578878872365357254934488499874634458035611735314852333385284490917847269715288646801873735993296715402592037713517452320483147842809745444986690654149913467700493737256955211571232501570657360888605846035563454484659560310510205947595243413010798157986002297428541275928934303520760068959273591433587247393869815693610214566539714832374650403564490542824258686768873467975197530860298137437936713441923175440800593664644909986802369114395067908731294255826802845456479991158839231754841874054758293415658597253883744412812970878877471654903952111768009630980001875302600143008136723366804468968201593285951035107840562320449044557615578970348809890951503768298784321853629785142048246210453591795923270665920518968800047501884061169829167966142089777173895769435149826295513196108200162410889262795601368741165501157917046408605092184488601394008593650573867760182498014561575721230717343906238086552045129938789113756375869958477785897986389771764355541254137604239770589016360531832831650468472148528436373611612792980662258158067759376990034993867969081300207589527277600238069732259867689685546752449193852301593439242316823702404382015486909935793416685479683656343746367452281410713009814486974126905086328177474736054261626790270193416111675192363079890403533063320440948458248387673270440582883074625020191002936687202392049854507726910465954495887514214281952729760428570012519011595184844491132985230258084837282645046924816617907700719652780634848836419844281048302874129529819966618730872569079656314174931886104679099472851637271672460040675476716502678783126577637107754814599219824037837751063154493844471090352890903025369723138641790405265507734919221106467150127010456258198769757830892557939403993347715332634264890001586824829469650698634615038913667335433465476911846695785132608133666404165047542867926222931307598019328550416820441780110565914614728453318868457589895487357947319774834245083914819220267306222507544924728537449815622840636415846735965309400132611643897912180161033988205406774522449367138690239842409438118082500340689282236830638396896273727898072217705908119661254537468582914036308397225309126505420216140354237699220756226704551008506717231284785873378354449103400605144239390861340574705688367224560591370541768897339860414784665255360354916765063210109239392799902681024504827017781823554532870750599583434570087372161370452284992080488493389484728916092936071665620823927857865884192699801722222392089203699299813210804664087842976096890346129986439939088916150385043608023555066832269953542362125808360030614501886945387380871166005174508089425082450478365440391863899307394107378578540312539418701361812751896722643561733421900374672063971315490004071726582759989889265050274294009715622013690894195933967346613161710290522022574026615223591146470811961196280280343037394664304755091217792737029679994406472874177207518881881661214842407019401827120324570310001027079181533514049274081440654276262102169951037205295041753499484300203635767261786333304343160468561824019916577096582388098140915259185587593924991342250918337890748416233934924045843398947871372332072116692176312244689687994178254059760126945500285430137342)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [299844891680778949317239820,6277865078067449064763244149208545178928109472078122886158,20284846164661863190820631143326736,309522645521136743473456145,33832327020621847998572786104050709,2270515502262327715239166976312189195297814,270825063190952745406735383,696962762638974773158428107024908833268772,1747775317240073450998956097252609201284139,421299389520684837372330971861484559748341158706014735927071908910,85080896313541645766305691673683797040,421298585929084018889074582614102073677389722200069262985213158449,51427755750134034982068582079915628341292307935192073868059700,295009337021345648611599413,3723878399419406447471489754166,1862087915222720129826064081976,308303831273901293109879866,301050276248127125394170939,1862087914484796308288990782524,4288337944261762636881930429501,308303831273901293109584959,37783526022810445784129,166173459780907564964967657078699664454,6277847112922297132821189771693550093583401206762448528455,37783417923224175551561,691536856232048340511687632346929394361418,10304662507381364878620179015967821,2505817945167323387346222490702,1043073831945619401334580895227701562232873623643208108635921533003421128680629268080679396447,421299991582917210349224937133667015697643607863135494947617383520,16772011610451488073078474793501454906436494434,421300394028676829067439478396364299373316484827536740826928817253,207399332594187935814356772380414839063144915209754960103477917421867147177992530426012778,2505874764828491296101365163115,127328348626174243326975206936975288358505081011112010961499584230073127849920567410107514,1043073831945619401334580895227701562232864641984315963319147222001549525225650672466619737231,15543011306906035562374903190548747242838981261678430309304682256294180017559666173082,3451292827079255402169411297485560766154435273317601539841527492551838,10304702164988673973479291074094239,6277865082451953976755952903819599677076958531045920515245,6277859087372014463712966725391678851772045004109004580019,33832327020622881016240913838122164,167502525477800362327216089487285265590,4120010747443595235205391852727,85080734143383199721572292067951682744,28272990837784340169194013318244677113855418849215077832990361585483949241,20609146729635817703698870047777979,421300394028643904358553698705123605618243584988172386090796623041,421299188604416386454392767294369373247121623572349010728319362243,51428221628774073528958121543923299993678004942315469833249989,2525623776427347999349089084641,6277820174524117849618601441374713467054746868810943735016,231608916922003560697658407547306228322371561254199910226711464211396450067694,22717259503955421771781237519951094,85080895838114635156693484116245718267,51427510455060678906149186927999919422403508390997549830612220,308303831273912289031169304,25962682755250377431154673724073255,85080896155033330728815108903802217795,1034583358044321563549685627262955068073375,6277772272346274280535789419921859118500089265811347449248,10304424826520156300107787429717414,8544979007735965956048933942047503497294189239112097908671468710365226044804397067852928419866111]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2424134575866134531686743660924667329023094408266912335761923183084536195046745362464194829186083685752609797484094510482701485624431955110252135630169073308345344671507486633066902572902855809263429663460048713616918138847549878843376500229732967271676479310908253184267181875809350360531133294323237757112648133174370196378539261753103866030027099414824701278527402338765852356968803527351409838077813463593763451964873011873402941267624421931613856617763218339209984419916313097791613148606067209753750349599690779995839371185893460059466825339670966256676644754232251066987277353029259827303944803810752110279330957218518356153529790019210556903782396032063919804112281250713580127728922380399197130785831033953900022670049866816590907794591701934917721270799188281885260835604398743270176115283724368316594628503840303928544122572563932436048838130941806459836353866621294294464507634294187366752640083600189836468194256788437823726173441705552345515099255361458685940370852166317721146990777942675281036590705114136911321541858350813278952377255171261011629800535221758437526781505453276783352417031232398749528916305182792570832853405955418301477677010872454661974508045938868362720260801971308280198562889246382726241782369400116079759423155221350316661656883295631668227903416448522129032499589283482547441965113493079819321083439942202830992828839291478120385788981221540123451670009978803918313987156034063254163218635144868495650029744800019636983948025187315182682945045078389153258057274859397419584856481759555639197382557287031489380777206546494974229987957871538532786542732058592872456758765165556617514708868239486314884943038086583680368284936561788204258990753854752834709501294754498558124497730954241568574989964887207231858407764059338924465226209064207188337005829148393229645304787988183999769255410418498497647891513978889635709020458336097078891782294539614743934119934619157998294457216736021246688474391341797450345148565840063749632851144054127917963267930093605337224212319459113869458050221922435766988963606283935528768343907937637385632479173991018600883512335994709840220293667412098479137910390919949824563941256510433285963217608339057113002726965210076760396996308816180930759507887410872448215879784647220794563558861826962576108378984142289264374665330019596272939801595127314337770755960774728277245129384588670772055477292880859994375404878284358657109779412698058510078961268083848668504004737402272384481669077937288357276932830272600190909352657112455477522959173382070050922632959101322175928703753472405428151142224064287951913853514050941950905685178212804266725070482778849430023927315164170472167008135220232148968030518190031795398831131941191814826367646877149823890843164925138333075106307510584252992409942189432650088861442440608027944516168525247710394874155732903091316716973998306282749263941542762559446121279062777505296026686300449832902050990534598208140731213027320473014250975488233953824506728046858364168978187817428983754166360684464064247202423145357592166100636649182919607040980660625013884858332961551637475037339854594577)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [212686865038518680231740483573186864857,301050276302176920407779034,3793161928547610526921206998798,25962722369331634563323470496048915,766329623089144809635716481924055068176113300844816148,3486193911581033170746695657238,305894244748919932557600537,421299991999890702610540548359980743841586876413148900785160365854,56375537992777484183331,24989077562166415892116873770608420,3451289534462785780921115277849709735335814133749836485565473554179884,47375814720003722127211,20608195903425058517593001971984238,421297581175850821863811618742687157491916600426276789236926785448,150543054743524128720993445034840717379498910590956,421294165647857081599174139318828205801045644850683549991650469881,20689919883639926552527413594499066,696950797233936253225192195804452646234111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 12777826438134427395379294841126464887803493744863520714271142455283065397608598730145110288315014264309054386424711568309229696912119909537662083699782382986838612642880049306701703611763415405980339317839878917542584905736946622566254393194917123962775077560219654051410168472416346886067923098742481683334395733977512766958179382569836345938681932372581892557284691718430705018747611390935405120255611877202374387559186292825030167528393911890381902092074245287170402653664663968585271354035008921007227916950583484472204861520951284339445803400098901628887176595398192522841864742854956065210415475418364254055278819850307110081620215787245725033081038690213499546841021553919623312384100906770298551112781351501265382050112506859254346400336896607769082852775281788660103328479031021118408650931970622697041436083318229097539973442235449978845177531605756221097285813302945459061898372888320961384454155308729394913374991495704868978419992968626902951690788706582008547129986168255304657623879408316622684304940450720867797507762153497996025681066298722253877972687293017296595273736586921168287935911998319336450228143748239153634710397108222259537826237577577803061209978766578577198956076002376364733208589333367388328850663190248621750956959285193819011166592660462355624424620145047337153642420958158195533179988633302155889356891144312414459332047291013843468712209648491084588926622244392310442412034325606136950653099052411179310457663584454358000512367019115287240672157144746221284565734726848812168561219761975028947790135616071024803547436127498073368875976682993105179077421859862000161553510242374869168955942276717078039835259498030663350745917784604132068204637340963888836943227657471885656873301968421547197820906548405176054988957862456037942651155262732120083702575269558353663847102261415343255424740769200586539388687265746312271869286311668448584118704917670804566143503784804954221497590463395459120523698341841251631084701307550008586276198852672826341649038856405634314231863703948523962210040722550971174103827465855903277463704839307695010221745389956178192421294494836856786576606991964542575126005578590361696549308246094425278945638321682367999912099004533839984371430663121911279144828307061491787115544577196945815897782066773554312481713113853148978876109520060620006373044269139815812737181695842487909020362861888778858876897778900980266516761657504603360523352356585344401091317503005288093287516708520232969516271998474659294669744102124932007783140675730671234501872161438144489220327891167466034060753835519327744451777405706215127618527132670424401530961629663667251481231714822609407568830966995869012765990509220138117258775092716710564907386174198765511693299055970349729343278484130968059612653417035682302981422266799439488645534913653146717524074983670724791960427432702951840446787203577422825084373475059057576)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [85080409535713575534448354480558090297,309522350517454505678579875,304684728561435147316406436,34535439787401395218597,275661653156333624854227110,231608916922003560697658407547306139092134943751396568162005679477759668267175,166172485690399667443894345171471870120,5500250414264378375193670251891318832356188021609264623778432795551913,5284570840927173256836334131195161786967090866228940043929603913558186,5351970707595049856323001668912710863651183727285291475132362939181227,5244130920926447297144333608564632340956635149595129185207948498184364,5459810494263652415501669729260789386345732304975453765056777380178093,646734718537689035245809037931966748328113936709551930855087286446,640152700308404211077189161201737346308182993247017611401692850351,659898754996258683583048791392425552367975823634620569761876158640,666480773225543507751668668122654954387906767097154889215270594737,673062791454828331920288544852884356407837710559689208668665030834,653316736766973859414428914662196150348044880172086250308481722547,127328348626174243326975206936975288358504714520523852867203302549228541555115158204393652,3031252380863288889958144851745971658797485981654923535226640201014259864944027829,231608916922003560697658407547306139092137602531906696487881492333552948357302,370025925398350694574968853972896931005552487994837230304006482029885623412919,231608916922003560697658407547306139092137603505581211801061854373078868699320,11151728446399926490721623331694037678528309438,45058051393653787649586546703493683874661892461212954754396584910863476927,34978161645170424457408,10973240797101630572086985925539460442811181249,167502525477800362327216087286110660802,766329623089144809635716481924055068176188068978764287]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 150121322888279414284387560063589006468251464454481842835471606366691575316312038489883646975740402905241769683416493057546246690629708542338554257001544949035054244728547407838585362077315029933799799715010490839023557480622593694427173547164612340709187165524647480928739151298685996735976771293172663050204850007873156631086530027810663127376477067179605185018064638321139163544834015638056584334978431658143194140287331717329190574683772540043158635266634406145176562010350714516658584355973569656599853795592255920788494607001392042897639158041158297198348629204470969788362659600435817072959169479681078540226560749743628336371944132332061514240081915366516276338916200811701471739672057290292884980028898319755090064648870353106520345543032037402328147803826211220281709298680252961521362132008578550994775469104867050737074431508823272175635126936125560189098035579747096066772824650696425561691036290171718847016323083467732502782797916682639009795023170909283874899561207704577660620635869983941249021629417184559680231105555622226966741249429115637090361795626719500548883896851244529619621459744094240459589726536042009674011199078662363165077539191115676485532122317060509903399126630641956225544983446238266672437434627420565751687648613523730067205341536422576774688440785139571110776195003203266332837417047769446267985408663419159592485886216334638372211324299450631927734124432510464067006740556675585759207888620923762550058833418881643182524706727891484936576933622933240121274780072245333891721078055637454584547868717184852639771477745754321826189939646585792378492783751345995044252237057754890245202006741588390132252411920162099965820437741609564094401313963584697572745669787457811121431510997061433435731507095412541366816156779049777265584362392757778514158910710478223956183498185597197136910687995316082177399650576335619000259475908028286834046461193434592895952290397391831940786746795396436720699122855046668095799938913953072521239610739000562003425643144219292286847768532823952955651886418711006259544636719207487118878097076875938655703110304676626838595074497924364028018343132965117907309868244488463086434488093690950988454829304275460096434576171031532926996911299808889288364120256637905316857150534507002327108141697428291255531379563789256672915195199314492448577660511579107533991284240415410963636359075387463864208006605472533694978542549341246610684521364291370266156901762005825770432460615215345273822694543882450776784708883754474841234017793321816599728239886127304494285002957316427129727675739363244212926173252460343264446877461476765603979853123985981526784029041794669075410686445878104088508578138528975060859861004259005331478022878434398356120610829521333001949761967574051283150181276131542458095098598232183537657674095908311816666968436865096816414780769589403930476444980288408912175182487691390298687511535846487311954243287119642431146954343333243326294403826985057197978639832126401538873631555231721)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [421300192450172742723009379878928314864900233315848355619582421522,28272572866455512780475879827552018932146190360482951777638427917062253077,28272572866455512780475879827552018932145378875895643847459091033331214870,231608916922003560697658407547306139092137602531886851969814432220335889852951,671417286897507125878133575670327005902854983106599672318440778264,645089213980367829203654068749409397823131209256462394504863033881,653316736766973859414428914662196150348044888584630293821606079002,640152700308404211077189161201737346308183001659561654914817206811,671417286897507125878133575670327005902854983696967549067277380124,651671232209652653372273945479638799843062153309364590707094071837,659898754996258683583048791392425552367975832637532490023837116958,28272572866455512780475879827552018932145703434068219234596501502822591008,231608916922003560697658407547306139092147572715539693937178622937735201729058,28272572866455512780475879827552018932145703552927394018648270794791332387,279557612997325083527494806877363204570966719845530715085649649153211183704613,2816295219168451876261944013818837225130618178630644105361304901440772927563901482,15543011306906035562374903190548741254700193385717324862402975545035452744580048628268,2282725271962898847750128914898803345742750085302065845798422625009924045707979310,22828642208924279482151427534091245956394023108952595036782434055549311669365872831025,211377918485466228951599830365589405783948564371439695307076523011674106422077837108587060,127328348626174243326975206936975288358505081011133802322666155437378338581792842411125302,150207160407062471966487813843530442451592457065107911568456853818499447383657543513877047,25317301342063957008588473190968608284075307032440791028256559955281414055028134292025,15543011306906035562374903190548741254700327271864259150573663998811447742981508934203,34156746505225290970786595963873852,34535439787402737396285,127328348626174243326975206936975337413336934540282083185488303215848652187652989100763710,30830530399284500837718460707809855,124962604658728682860790290540601453128,421299188604389444402459401654224346285821014109126338399786412618,231608916922003560697658407547306139092150231739448625309972427227007025293899,37488324114019323521613,231608916922003560697658407547306139092137603018833096710953335439622203648597,25962752021863400093072137554733654,3451241809004688405817142732951041927431861721975635919992187811506793,30586943388243852857990029369289325,25962752060549764190501019967269534,25962603507745049944881226211928771,51427510514925247517483573152885465732691611658949384675273489,28272572899366407420454033268468788949349686649902467847146909390456761126,25560134953592173142453405929321548148136581844110169596161340875548597151780959988519,6277844119766943879132013290517291247589537699706866936618,3050356800613450082207563688748,170161711725221008893883255327849786162,51428246235517753123363032454537726149667506386502247591095095,6277772282211588743928149095245787537131991637421513419577,168831915257431469141022581931340966715,2379064290208345922342539974426031685076670717197474973351901706765680777699830588,212686865038479993277221117149928270653,1897340247425053169235217674627531891442911039940409191053148202488530949750172479,25962752021863400093065534578928492,231612230582587632684893357633634136169170345680848546599980439586827194379210,309522350427393520863947723,177067714916204190403747768858245893591677356699393631412224521511121680908950864650709975,421300193161397351450829006137690826406246490735920694989501672408,51428246148702727383179855277232256329935120180909003693796314,3783299521305050683868794792923,2436561008569273250905637596124,24339961177118580614623372737948637,309521760167592153471822815,37192095100820371057633,421299992073462462655285474591172611412334590352900200049006783460,51427657670423073676108676315912876234418352538829127098477541,51427657670423073676108676315912876234418352538829123340381158,51427657670423073676108676315912876234418352646926514613824487,51427657670423073676108676315912876234418352538829128172219368,34683500108955326229481,34683752310534458977258,34093276356190658505707,30256281531265033841644,37488107835667181775853,305885979580635437107129326,51427927410595835246899332035770855062493351615046459013377007,37783489987423336541168,309522350283216747520437233,284125610047548079493065714,280504588657459513487666163,127621141789840449527562638242456022005,1257893372483076767402978749430,3486192698523052831414101715959,9980015230933755707253020429003768,1897340247425053169235217674627531891442894706386716212944785659781191716324551675,1897340247425053169235217674627532622416867829794730262343319907709774242323377148,51428123608937547174608492101363438973139004696220170374786045,164842852383184686497463024529152027646,22828642208924279482151427534091245956394023108952595036762641522030580960517583318015]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1633855640590100100035580569012604255155850170665253048260973322360396467351204444952762594537547214816475100397292228689340198447964419920706063994918042598673251090356516613695945128784986334862795371463312334981204412430974758947624720328286193503329310339478925423431642420166177318051619108911295592418339939144500966276488369703016349976416621498658871098408760835386008706467568264305214073412826280734623942536884169451019045360071353474642521520449981837737218049222012737230008664632089448477004179035787099250046464222626618587517278108435529877841968470919113907235945936833086914005506146488156908514399180090396097305646402768513308515667628935370231753815132194487972017482316247209256415615008215377788354956469451779817303936089941822268580615586182615958293857194444907262388959014420789934754102366246921096539792027664813398926813520938411218061395224343655298408675271663683892816367460913055090369589404795030362996072282892631900838887861519473273441334781729475384313670179961471177074673107091619188611719976328071188293471863925474996797895468158052368928846427812251827229412259689012386585964095038816910369481243138330167660919428166331631947029556966073677670665643790904558958134360368309836111045257297724338181692351661770127167800712796146188444870364066621642103503463504134469517629626266501165671547744902339841091501827289628830612236103828975724962835342799618906987141470299561090625794642119944825797536629771728328364144907610204370038793540386086034840595955289280468701980263536937601424143671506668851566784770103245239424343819285058333865059601603694030364621717513180819395111229392598834028746017031253675463183176885684642130128176755588633816766448794861368161038173308357840435394429829442867159455690596368202592446951642619587843558144905502660096344960447664578287836767372024960081370302269315333807183028702419575690653280978614347038066344607204623778993424781552007006109481593667160828939787123522143232798600598235335469800242981877452095688199169022042456359690287416538476613047889012187867607710722646107734162157964200460612489293359621924582832405243166924287529038034661529524696940420781127556989757073505863234222579507930534725370133822729567403242959444760763474519376594354788806553604385776375258010014034877889604611797547715714169257938276780491519227086111050868059793212010564336721964314493074256416850320446313476709202040810746685649576294280301725563041260622637852495159661498204330480512382977879073924259113710867856758425326947819757286597305909469350613570632395858469504003122229263535595976138125558777717628510492734874806396109969370728350266326042288822767059254496603962134908911970142503743422550540540226100441789391464340030656791125316787913509899567692957430340708731806108423604796730747304604729366284040434892953134723711204326095243526840096731193544947490899755278236076476663957557174465680569289847534586937436869099953289950610632953540589958064504972012314663098790237877996748990529590017799419034003523050313538446040256185130860040900348365114786540353879944697280448150052786350881162088817396599841720683078485895620323714309108786973167444166027042183533662367317224585346353914652783031434462924805629579314)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1043073831945619401334580895227701562232870629756970231822065460998068215433816054309774633985,51428123608934258349909594928494182895008721659834407463595010,1715311620422263458881358244847633386893694888162376985834681283085025225122864295163856727047,696981374102783355931824569079836967971848,1043073831945619401334580895227701964090056167753901600691336688972798880454947508962590501913,231608916922003560697658407547306139092137602775414416498034439898491607198746,3090490886482416627024960106319410191016391722317869612590001777923404519569140796,421294165647857081599174139314175339928142626882412194198973590621,15543011306906035562374903190548747242838981267124277732603553846841223669542885829728,30505942512520507894598563736071265,4248752881947676631532667874408,10080231899583740070702843256882801742343744784608166384261241163304142316231079458485147941186727,421294165647857081599174139314175339908329540739051954610778680510,421299188113895080854087160704778930677725578182967882623344717078,51428270668631381237401589010784690740927425516962991555489048,10142274488417794773575698454850848,421294165647857081599174139314175339908329540739051943615662402938,3451241804987245212460434549261724384529035597734314837194579310292463,1532004245303359058065690577791184788478196427231512303060175709796488208238338833211727293950,153191099825521191819420107332411367492195193612992953105108321590922643231006959432445439]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 893468061067644990787235985227573924854281227897375606950577734498809911656753251611094734072692607861251325648654087808684020330482708838361560712547440012138763965781435187127316972089163335264035421574333689504247297779594321942116258115554595626384577066533004641387946374636445205598446393782669160464781016706885488161560823283706952324289979458705086621248768826811656236891748190756642007552812411129797191365230641535788016264134268571259244813824312421251591879638136899506771844923871478880828280753282682702851017042531562356467821149171381890676804817813504787617474168065143528106031810930902827141342103062030591395539595150153961356072633689930584606894949521618864596823004425415669686942146341325055169508713792745526766572870132928715563973350032924672296107978437913248706616113767003266806821829818749219758731873783758407809037358746534441813096246373153919131830241709657333704054237456890736290655302048962783314548033377874948638101345232151793725597782292705454613257995292002046458591723817406709261230802889409290658690587022853430194805192355681992057635226975522163607593301401561545316018765347449324540414725353918958699916455960453728184228965909316985518321822874041320135525847280945453903612159677488980952536802754104962383339599110449587025957468950248561691563484965835133440917710901571772056266818024692699062847836064746439198972231285752357653354353699188787421563324616227577060527591710163617818810411861400523907558591765438189561038474510371054154388797345846331417717844918171259454606998315092818164315648844792643665793660296703076412379465778480895941509967168699343500747824310034298710385066853103195181458924218404058990810737840323353394119337272792069585844976344501363241571121877099490659640261278945345608501201234151355390067759607465969567438418540263868072309823069456103745797459879693444263480305191636500548085926389771232869939882762743639869667687047420188872481913678104241278960889197591167896548120597836350466965870923266915691025588038996515656376341796722040767503578954334288350846669868494572768101883072534325351516531802840834774603111913156560630130158408188242410012213132753475549227623293097258200184884205844889749798372816147531960255964561056359055249992274821028389963831891725014955357917438513430948331218431750442278440767417858614574795916604330753806503394719784453121159889934236222605425611454196302575903141683499970409493174527887207712439032317614033656283224576233057923925099574612265763401632666688041892361201451465095636354457630696666390113172578835250045903725594942468238093652987678489659953858690512394155013636656860663520152766891199082487583651425980686626661370569535599971767281114299325708260485881110071893255341135774446827549647493551144623315329640294567369527566672350096040444313889713215384660957210091959797407730555276229714773674085520997229968618116266081946650288512803701564278154)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2823705912879640112769052556859393251233227457649245339155199685534513673291148821,51427510455060678906149186927999919422403508390997549831695921,309522350427382513131171378,231608916922003560697658407547306139092134943751455994123579675351144724573747,2379064290208345922342539974426031685076670703903571897843038041002069559289359937,3090490886482416627024960106319410190927161489689267523301465437146687827797126729,3783299521305122719464814521931,305895129976396709213679180,51428221688648872785541961061625831214760807073531034022096462,51428148107910824285340600456066128707420660736905683345518161,212686865157380271538707378892490714706,421294166162787556317079653002171287766138279981768299873274441299,51427510455060678906149188922572149176196344939225504357297754,28272707718851020508234030060160362890335131915911986481960341441470541403,51428246232531539902886665066918047115219961106590264227966559,51427657670423073676108676315912876234418352538829099717897826,37192960009647294951014,421295170768784433378398305801542650000976692289490490886236417640,15543218835278412867578902038139683361016992193348148296522916593293125095511232360046,127330048876486355743758623466451700580190997153972147579858336057068938523923261447515762,6277841126611947459144749720847054677828198676743702457973,51428246235515924819046897383508584449078947660367313180733046,2446396823281625134151064530551,6277772280019336287931794717969981729922980479141575667320,421300192450172742723009374431086643854828504522006584649647042171,37192671700111677238908,421299991999890702610540548359980743841586876413148900776033398401,442483380261466877296324226,2198811231504868485608413638276,15543011306906035562374903190548747242838981267122948180059490204488908577178909453973,14273783760237689138258588106486316309147037334,51427755750139150773038903741285802671324566602339467448823447,421299991681092707397492197277102213779467185007625137873401163449,309522350283216752083873466,51427510455060678906149186927999869898744467412422916473368267,29856974723799011426673701659520717,51428221688655085594770088841409583962592188717437090075520720,6277859094679522650367481316410103014467836242865514000084,421299991901787042752297631911634684931667865080555554157498740437,231610794736276294193720169539187255717768635812799743055784576536859030859492,421296175105148907714986844251377660313980734817602526712582909713,84416120086082913803342902408424959808,1897340247425053169235217674627532622416867830459506559155702534327989247438761793,6277772272346274280535789419921861537090156704371873427292,6277859085543710147577895696249978262327658791715335843797,5709682305021128614982271691762444252172267478,85080896392775852466333774888106897370,28272963881132700508252043669858711511153364884434124713278447108033523676,4288397186349830670736786534365,51428000949416188840962518606727677232630433967147468648099807,3451258267465789689449002936015444023390397472661867118948547852251104,2971186667128732985179490136033,6277832147145530864375307365960863078845243890192350457826,421299992220591014409845975393829099009297689002242676727395659749,421299188236590514229270655425794650172910604723859861313733013482,1897367392490846120760050303338906468312113842860640032258341781957744902162624510,3451282950235016760079219780775417547418962451963343168116479512293375]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 243125146863057431304504852768106045071468535456314524487485504194221887628977255160713797584857010100131536946479784815138771249647406864453379804665892253580348888806924855748168191310833321120123139858639477303208165127987238874831735680706786740069951896539195545695532767127119604674973656802235115774222330992507043819079850080755692829618751217420530218365351898487778809006538930027460279437043247601044277979855966750478607835061808194775050407681154102037800222235535198209276728712981590421577941987291411422672327741834284660104919627814878099968143199578679949733096444527153130154335348045696528875893578029410435492150466517224260637322446508716670133333998106064803407342060426023849200480309335474027279625670551885320080094886026785525932432134710807164253906124980852806577825193358860507070125173912198513736709948860502202389891038592057799328105677431349511595665041728823304982897746311192560524122146446440035381447280483283351992149521900212726312210652719881867772891612859701972019544357399873802130593514906267917671794063230440290159988425958496104773313673869460608794795435492400382815858653612854492361060341639754624581533395118550428166585156029686551492295047854815332891334671035244914046892787821351005216682060974057438801347610279962117275559154483292121757988494910192095318251403890132197440253863395240461109049605383387917482780376552337046173205384941061339144048802781681052517783172593327555514443441666933973643837663918471495297992972969303428972849943573031137718640032504052909834959873630930966577862271728428844648439533629141706862254957444072288695400614720443442794994268089162984081380716221350306339585801320167979657591740443357802011730695443853024501185546579797864665853435839389282245443730303491042794683810954292576894775513988081487439102018779034824802029930180740182163593593276025455417690987916463406779839407164149250498843137370092236336830239242747002193367673545648762205625178772010063000514101210068223744636754641939580193454830195444697285045852843630274961392421580219625845172967587159585001545795630966005619645299719163937297751640157951123300137870389269717707895615205159086244139390711847617448164551639784095736556833475623927465574802700588555932250716088119397083393656859840231210734717949062979183577230826075294492828466269819961936460811225196903187421931362802106688030629288830677884944548703006502644507353332139924113393879053918702079218342565161601914086526792456451755245003598599728532448497986008164055230559007904083457045525398324811640343029067344435771513874030009329444521717804218640771068602327847453145082187214784151622192289568740619564915606631897579263698622460027309727587341709062479590572754056709003048121014599040197890531881453611076016326119716985977327749947591259546891032316185277918919318470400722028883262585523373675371985165293621196915648896938133963143417711586428237899707148392001684241215275543828015963429363385431684310759218948488126714894112255815250292949008590615817919693896746050256)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421299188261110444345563167567505828488981146239416836314335817728,421299188261125412679957301342468341078116618231033397461457842177,421299188457284841910791075212336760553356193734232005100958920706,10714353050872760251413865325901887526366422743568729757374289086212115134267166349984435021000720,70159126455017872998844341213748784133522611548188,276875449727126210991501341,3120133661327169573053394278481634295426828838392354726651539567327482805900029983,6277784256659878805348483667586543188637052572911986454560,28272572866455914539518847677800519811668167702693462474025401906929872931,421299992196062104462475126553775659178994563651027452753842810917,1238070616261937829774353149990,307104350277328781467856935,270825064307845452188921898,304684727750620068489146415,37192095212952838647857,6277772283673937831355332598634886987655786338158695067698,37488252021240913506377,168167464004140318298998057034499403852,51427927416580318630345142789472930700543100396916014662824016,421297581494720654266884318968496173187764081776064879968245788754,6277772279288585469266343258838417870518635757407258816597,28272734691963934441981850260138873905119967628621250216531125464428982361,1548300533114034946755838143298459813766608174380884394556992258458201138682411422534750253152,2337507670653596717378963681377,305886274800611404637089890,97342670735148741846206977105562715761454802085034199066794668592187202715915722495078281913448280167,19489294665386769795830087470498051564148086515281714008143117806544276581451813400744,2327553369994023124183250972880,1307904425155366241627669107165757754683401213814542206710728648219239037099126725560478183742,8544860831298514135732886693705331197811700724885160826130612049390631306128351742015928902922559,6277820174524117849618601441344992024008543619503212474756,3451250038938568711068857770763797385526897834252096559990772411412880,51428246148702727383179855277232256329935120180902411187433874,28272734691963934441966876810310598063232263877541529287779669456306057619,12716840897048613453659198175435842633806458233275899075259445285210238985237435007356847837688216,2387027685648748032800162623898,3451291176551815108386892795355801322570546397421165196527467794543023,28272977333128438847129072409699584560023096849354399857320318375000551908,3451291181373413890853773923918109123484806668623838716046032120328678,28272977357812815183898427604476673898578029859007515675987825051124904441,307095495119478693920682490,716802535194784573652750994477690376395467316372158272543291990410619347494130875597584332023186320044543]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1650974362325150694945975400199266238873376603718145681254735253983806021078271118031368173431086801082656084797784380368478815443010238403404281357401518059893744163828144513876170001210233420673458410327995740051299142895742762733372226948168108310983860851333655303381506180893842215949985339517231791643339973056120304748729092303219771390854627378209591720799572651999435807268766499547226154107157029208433863582414191972170871185044921191646058281533058411135954981612902147075525879305026063424689414874345493456746356313585355350353176691877475052814710686337185292669477431435252623408325411447680188088445485971457930439512225672984457095319435710592565780976688632480956779079238017022822898092519964792845225312119025511326891499530086766599715585089807501462434920766865294066994740355233513911537829495753116013671452885202457329040572776877440121526086027179882038833855676530848604730410648964532554194006393734431952061661588000194330280123943164599636768557388476426538348006611330701340370247573026574522779954320724272454319102245763281177637824091415102366292962717422011330204249810810517745630705569519447255188721029915728913008509527675103402169099429707447944322408542210773334082368650071049894994337893766681787206953967475882118141599587826311570959324902944049898025361523128597525356679576857514954167853578718700029629801226548494258682341597974258527509943687590718285174924942233433984830504732629409261619164567385555753513385506803096411455492742635187633238136970303496873868214633188703461844610376676720059572054712440965400747909635883557490185644274972889975598836488626484851504441914195731168840731992790342065384011097849791536249449920472332345564468633017167205637585165215340399744870330124134012924178770814981994030796087147911389703937330736188651996938150510644885254476652583874732891498791341288255992138109687796796598867957641097165761462817670559630609817418896742047301667766116378639272632829444744320635242591891707358123872028604773041550140159392232970103541870940476585174744892944365757793715077190559744853887836066846648311814172555586858464981924744549033540153871340467940968405960718014417892897001543928775733563451384995200160590259967586396757833914406410825763318149795985135428527102064960390299872020899608602740389202152373298155065726798125347953647395453402700394041417274307193330727910377288763540808953376389498687905163834823406918784552405098355683957351103340687753827810056246010120763154625128204480833019313011814299612852676171149482678042293852340223933151305248449491230399836828932102362944975253659224933381707005602510615701301686132888441493946793460689213860119160856041565763331608001048147657481556692911140710676096731014726438409966510638830697186863268491331533975138760902150416270158688619292796908186259449556893716951082680644117233593667538270344270038245838161277163956642385588585115268021700821642970837571418194204575350062576297186775378954985121733839976869776526973431530521432)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421300192450172742723009374431086643854828504520943622985522360972,696981374021653712682104292167166415254171,421300192450172742723009374433081216134099902028950961591332123320,28272667278925797184590639033533761181074453584489453125895355503169778361,84217697813886016453279867138697538921898459148679883582545077417763803753556835169778220719508599497,28272977357811006593874115984737133600051424438080528020534495069273535273,3451291176551815108386892795339461786458755111462424962756132293522269,377257188291310623416132825478443626822163269407164911975442670283687077917543,2371653599810427298023795654225913368609829943590703188246034801035167636092924803,421300193136826527463777961631969014850511226792595240815613457284,6277772272346274280535789419921859118499008401900779090821,51428221703620862361038534723815316649606926838713839315596166,421294165647857081599174155653711532898559215392827664323434525576,65773996991490511712650031056627366643918682502027,84416120086082913803378940003683939213,28272802091830602318581336927676591454196651721482306567962328223454606222,3763492480381408793662777602960,51428221679669407662433970606890069576058499643573549686600594,421299992073462461193293220865902019499535971834618916425178559382,51427755750140247300680315492025671982592032722274716505879447,6277772272346274280535789419921859118500143309006876455832,84416120086082918526285916394553652124,2060180081139954184440602866590,6277772272346274280535789419921859118498720160526826746783,10385851615280202795499763614626721,766338758901647599221336642052435314158125630730187685,341072160404649312346266892663228655618016399199152235713112175281214224905126,28272950399509844000555527359877015762978263614742286054464714353128256443,1897360153387205351601340453659166015594403520447385881954962315404699996312056771,28272869506506811210993846800816167729000906762409658941029153580963345353,70000434644345423817943358136515705706892457328288340337820047039316932242146642654002288781349925859,1897365581141388350793782623094212539611634850194366136959359476102670572600964083,231611346835535883486969931300804370056629020933862252908441281318721124840438,8544974932171193697289469742224178597839520878588360053441516468871519594207109638341969161532415]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 599910831484523315344426157161734805703068104628525170314856549729142554970770972491623595577564341372767137658401449602960638948527894198757470834586504523444029740670102067929187380682708774438150379912919607427039862814095276098249970322209182081294098272328169666854678249475937998529380453006632735830520192277944631867233806588851431718845664201796967068960402212129761749394661843450126511837825532401660696733252345751497391226744549456122040051176935754220810066421060707320571598055030221961831603746943154986281891980774956032108663138291636323896848636940864039205052139701388192110990390650331932072742414623073698774174704193129601620120353615621563499786150244180458707103951298713885731701125480735141499897106475519335295868686202417237713044033687199421509958205015001665892859579202776574707788833851660662028835267788363781411417202356740083410875734977588282445523546610151709674806842922612839593793371300179812041412587304038514750623020091693706354683940704102642838199050079529649856166344559206405517398946291274185797916788333463791855887363912382927404298804607656376730548048930238001463501050227991314855759698449062039773162229122505982750586230542038394557527271264916141238068259909759334651366595738615379140010660386174132549510810353242567034208101055359724221096201209600778318120803084404157666957871662668185584220323776046481452048891770555224666019081334760756958500558451215369022946341418011048995607174520332555239912350073611296181117964811930015810327819170713963670586838838214650637346402962517397610698038018504571748441728865391014277828698974043459172731471178425045289017337211426181879908638078096293859327437436182545067579568120933912143308594670189839230927610150410481733592826069501066816706343017662329509782570723760040412061232551072900289666726375850588313212086032805745387825556325903587656153971990481839739804676777516779031897281402057063119823717737222915159016878904667271559140130513468542957930189475141016382750240999637235474158812587913464028726354828284753009867690550359743327958335132977699746041876705358894704457566791623357065925412237346318799608844172154889446987838193061557927040882218242187193937731250107264709992517485209066134867741788994289293519323807980665162096461378328481333551479403418144731931195164462143625760604741771364287383794525188373681968650539946023069260963100221977240413416451503763570949793488432406778698184347327655927197674881770153800907486550590946300739189755519191359875880294945669518356751845798748932311374149598576544340928772715155845803819021098412076743605274322113622247786335752347457788739099239174642314010755695971255184164931209087939646602369623635344898712369823315737222949852677566761734462522575417117897538134881066140905950604215749684192649615578019318516168443021082288590660163915003995701760804727271211692347606551684630858377133060513180933530644093338333)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451287885542700465974808485401100660415357521418478242283609801372699,2198811231504868485607339897885,20284826335856732030056890752545827,1897340247425053169235217674627531891442911042599514744666439860221131690380932132,51427510517918402870737262329366612276139926755586923555992627,231608916922003560697658407547306139092152226879823577229789967938860807402567,51427510455060678906149186927999879808322250880335067994862699,421294166064746754182801324629226595549066959700391450398927631468,421300192818097398209397126041185724269100016325825759053671216237,421297179686652796711946361436888897831045940715216265143024792686,421299188334685198640583313466594290703350697183358748135561376879,51428123576009548482864445186123481676285305676099740442571888,421300393685322987337457521838694132429946427112377481499608626289,421300393685355923738534822475623748060956688148748573058901750898,3451289532052427850172370423358888412015984334630841530465339739223157,231609800776942817200854655134969409575941885045760556162424230562387226539126,6277865071854416654956248739722219966504358479246323528825,3451287890364299248441689613979742014211517431752681340460800102151290,3451281305333061130631914227461832861669817621081121696932463446865019,421300394028601988491416626110963866511615684242975044868735513725,421300192818106377675456887108715167708712225168698525103215260798,51428221703614649551810406944031563894520219263489157761348735,231608917043329902919030921663531476061995960572603075654488367021797514949761,421299992073444502260237045653768424942330792287499257135381099653,421299991901772074782119246940337887984057482223909137118590678150,51427731230209034881940175603658703148425979953037172976923785,231612120087249514804961061348150708959843149370467481298241509219446740399242,51428221703614649551810406944031563894520219263489157761348747,51428221628781746590965517548977840326156558878801357746484364,28272680767133081985326435557767972347589837255248218605463943863380227215,4129911850349087022102288151696,21614711293481956836394991315703844432577802331468949147000063659844589851201596175506,15543174376547986240318180996375887999749353639508973072420648340023909601243290678419,1897360153276709992081255164515432957113501540790995572204819898638384993733457044,127329684448183466107874937750585204270849601945306005667664306234686299166814592536425622,11240599273716798338982554852473597286208156823,1897365583129023846145847789443310344919418646172022316175865532769419806517769370,15543189210600941372713494631010195437858587415421584996685435921778411469582848242847,231612120114225918125530302585515034728130527040146252150024960357727701578914,2505820363166608626788286248100,28272896459870455011421465519987211533028547971832329287891432973849080998,3179183572322485750744373572776,51428221628774073528958121543923299986422679047036665190429865,85080896392741996492780444898810442923,421297179588564102630469713434425244653813944120744195273730208940,301049538324314384413734062,197454325104832519490110467041190253937846104369158210585587064812154726392497534149473464,28272572899366407420454033268334935470186831139859251572698671059876197561,421294969901528901004613863056281107355641704869185083742017041594,28272950358365802217265631112539637418855900062907617388730437024797439164,84416120086082913803270827221932487869,3486193909219849949115162047679,51428197108845419674736387810127387521250908538835293678023872,1219712916790592719588765359181603856692421,20284657932486665673476864577287369,2079954714274128687559286910703878406124748,406215605348722648052937934,1043073831945619401334580895227701562232873618527194043742013475742991957230583999514874262761,421299992196071083927687437525024517433192153505616685058701407491,212686865038479994162790933477553124646,51428221628781746590965517548977840326156558878801357746484534,6277862078699063401267072177396515665275283225187410261385,421294969901528901004613863054286535076370307066696407886077375882,766340952269315082732645785974509011274786219939509711,766340951154207044073795073697322715724022336852506088,3451281303524961591696703916816320705156796833879355008823128633619955,766340951154103595575713957485622554504926572171408884,231612009659304672736418753591487189287022675181036247102602166666171362620919,421300393317428275096793817177678144781532759367638933200975443449,421300393562723344068186413170026370218307611165746182928148477439]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 15082439134452475902243179520588814321259473684118241330955436803911837648068029361221923239155375797221314215621913095204531139092616140605825443940986485019989024787612305125059995358332607130270923114816917108283163201920199288505184057361553284211197584862453412255465866766581774637300661962672025751953693532036817466118431177736900394138800125605584545515636927404676643988489709251762005878575140442519671357270804323410206560649905718170643373178704332193184882816419640523506459495259791247257426100584993640329238445259473830878200627505994674645371932146147392353388494861545453109908185161005037351953421181954054491278397675770521538080858363178793953141471892261242746019085007197210926592424975601173899665017848162738918700371934977382610368514577402635819952991986920621847828972584962585542870703342393654003733845920917923953907055128286328404220358478873651541825902166459373100810555664787843116551071328009071320044638730905926094182470397402820126955635152659787121445522373942041508253859178801746042320978266293801746911690724354428057149847297475758287496957152757236304334617920445038261895386172659025570575490051432228975684446832183293666832584909225537278948415425708977287782005814158325654802699164038659043037867379158496299930059590848057806616816046513227593429487964173860726268507039311054226141313809656233451685003777662589440538387380552084441414660311743185100795615604909404304661293187066304788133554489317832776010086322136069429084667400437199346249722431830622018344866035675496278080065097475979353347558754582888774479220992830102741828005206556951936272009953969205339078731966386613663799251326178773909545718707927419167867955226430809726948676783321616407654417128667108270861894717744838582071696026259385432831905218548194696766620597378541956647140638662515159232961133037721027568265738299996652324517052079638255118234205392444935196282171337268013262150858708418186345226192312243116232758178686679030168422793593536150306602528494125678703700379357634470380640395836335357413387507830478772701731828183221919892283870735338233760874394120286143991546784278411521273076775047399290350912245880825591969416367022660490747462511972624908290700826106671790438330478597511169946097366098684185813963920726972833109543180321352535268868040112630451552892215479521657731478925142481601175492264799353061674645570697297360298800098652647641463145747392245265672635631349153459560988173509618525535641695767125748199925348702299438625562259317378069176362695700065620253768631477464979941673304541580460712754944102268909405158327370734506809106702861565174818135249126267985275774270909217394612366116690600832906836133413366892964043750889368987100814272072588019229676668859781910053274037334570971016222128309836879038430176159964781288454949625667676720341048882704960398537431775745295572601220710472572380342879680885601450898871204894685344780482356983096312618215701967793393636513066694314365267984958163147725682035821979650363843980384470626799039948125323097284068513951859651778999157360695493588035383933814961112344144545424158355762801514003578968629340421646934271289636756956224154697790570097128988785116)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [80427462394501090957596725452319897115,51428270728506180493985428528730700017399356941866517419800222,766340951154103595575713947576056282742054114064348862,3723878399419406489255348451007,51428221688650701089858096132654972908094039868378122277893824,766329623089144809635716481924055068176291423071778527,51427510455060678906149186927999869898744467448451713492563680,421298987246639548480302717959517387982876608589053643198093866885,5709682301696273456530777796160423772669622154,421298987246639548480302717959517387982876611983254552760651364235,10304583298561663656052465455249301,1694941260658918598018673787963539605283180208611070028984084547791902438784804984905435953055,2476175087612057426159769204640,231608916922003560697658407547306139092151562265825620693324894261761298151332,23131798863643065072518092705807718590678066374630837888927917529977798914090155849688,28272896438472467915986041778375609895778100931939428079868562851180591091,258615013937361739934086301638495036781016394344357756191495472181721159183083028896561153933680382227580592672600092048569743359]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 8772524502111300300020214322502502082048695907730954697257119999961924431428561679965982208960442630320903535317247197210004348059393270766016186057363012215427092793513506958860476671754765193162994947761629441095438660750880285171877024392170878144355229086247456369766737244264022365892785914764310862667552045178563602635236422743757358413274265812695543334996171257962152286817243901610864336927214535902611787931266534751616624698131047611257575481288377825849227960504570148965824261531214492076230657828167207945458836870269778943257486025516783330275977239256892901422502477840504304647335755436704926135800761376835910720731652270660375293281774371815960118451010602349743959249191136518314015062976106507542092688189334680716739051110732140116630603425938950617841817520336503488046314431597718564085980754573879956007420661047308308758577867628152349560261471654898651814874842062092174993985626063358324026835858940453337256160697050268812712641807554545904645693188260860882921937770757773906465397888087298423441447257036773665657825733497962103035322924563770819914276342729524134499341226824063448174758520101071136936983200090457883595267945125925267826253968760122236425162245365757508088386519134020313065884803114537392549965159355449464421737047199034359564895884651059370817133308621449182610786656841382914245696604181962118741297136764692918363340504356357189141265619986530939917268833910949646929588785083699218388167913569490750567246058359984820720019290286844080634736586933504102340902198149869889976353350375801353143034043312362437847776847461140864739052279498551715127991288573706436998694596921167514704573706058600616512202177990773511947893534904383735479191057657441190379128266338374840117544222681063747920151749582470999414918933818879427099633180925552208024316775636084464888738829155855718188811675548766674798517582497268584906859694371047666007680007005323834752088922041391723522288512691790966235198830104395784556695612529154874477389720750345409283943951587014297443269411575141030565716202077545029529303438641087673286974731323904593074922102755937004466733465513409329757004564954227130997109793232926736653820515196049388973623740077840874438777439855141310480709659466038760196588564287689098873742348160426399625008998412327185688353790522643119017070525689185023121412962603842548482968976011563840913955464133877903317353649249652557590792247089943008820158180105616280567274636875588891535974695372650288775285845231355002437044851377576906579084819999387632973338695870641869336914336052667710917789572304461971747199818360543201192779349810299879417378130953478280116637881505826056317288929596120779673608357584354790799067934553153355469443279618198733955183374987268730573164594714646443138628826875314294318207505696551028159171684813957168075962714882212088230455882660912126677448)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1897362867595513223317782240514007065697794808674380430961828785800753704947071213,51428221703614649551810406944031563894520219263489157761349873,51427510455060678906149186927999869898749189850963380156807560,6277772272346274280535789419921859118499080477088345766329,51428221628774073528958122208699586877152875065581063086815674,51427510455060678906149186927999869898753174347692098855385597,2476107384224474260752938383870,5709682306350762258959260598074730257478334975]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 11208131249651918783997158708460324296484860519515869889506913214300127761164346412994608311722960544211882928213277397912888549973490944687953941327480870988927289825415472667860583321451245966453005696418140369366990672832970172459390518566358415716454979074923200553149902100236411489655467791253016951647605840700540096782093472565038325794945523464521565798778988336229701180177223688621118730106966666296317844279951180399771371441966686443958698801377473058195942923812128544128021515560533908465323702319771199492278807924313733004086848721249827112592553823698282287312346405072800751490318050066347260382409033861876990310507991981633010989680798053002177531044891867011024161886566017973832185653283566018235166522197141708326267844979166953916367433159327751228822660913170585531665626169739961005582931921636548531368791631246667576772280634262254116860857811498942894570133180629679104125134279670733656688179403721578224921518019151480821140349368282337372233954143239913210167652228432104112122302123701334593472603899488692125623525900478326580912193741303063758658583412689454148956459057289261334791886352468697138695421027842210448530171498815878491571481937791196179659725195905456866167718322479550258636596289219757132614424751484828572899541971542080836922985776334134784774315851941479323718278619687206886318616732316891654348469932833331386526261930907578362113641370381829141318433716502484805149884037988528643195853317039298415742745333146344056838683465948731858871171846365961323449159240849185383839789873134554623651199137020539203745495060659682177754948984888080781474961305663523594477487688192079612368829955972389007580105056215442197454631904719151819012884044684804059042069247987424839199972452846272842600007812867588810816404152305562291596318468173920919912197271878224862204181342542761478629494753520443303712719977763222677266385418122359588897607808061648784967411328832356477196154893943553052186560476742190596282715917972063315615046598067570161614818926935258685647081499059197000706910811173941173216376571506133365828236901819574041580089106643166128131042181688154566338692620534345510654788980980059603588360442462224709049865375619630788200066870190005013357530654983326120664866604092748803452874354322983190974431617186914839984315296061046337457433871144554895551821872356205479351109328153037218762787055484659023743490821636323120643002078388241972985801894549724707485562265287285462518258717488358652530699295195683350939112069800549418975036952300824282664323632350135050956366982354423345480363773912551927156816896300318181111006401360796850271920857873219109004124352951641715194954771275887371300081297025311034437573780122316383023815958352705067220053207930589302440799946273459340783876256856085549893973802398627428178808227364986647365682703628614644943707320658159994745)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28272963874549276085578850711602854893602590827958817475397843964279405073,51427510455060678906149186927999869898753175212383227310520875,51427608630557727173414778204868961801314734695346774840982312,51428197108845419674736387810127387520041244345219487821642538,6277772272346274280535789419921859118500071293197502298924,51427510529891024283752019035291198419706350266751233113209648,51427510455060678906149188257958151277693039952004509875616572,6277859087372014463712966725391678850886385104764993289023,6277772272346274280536454439657097095472656039072066976576,28272572866455512780475879827552018932147245204258009062826590133199616834,2786699488394077085223562931407622797411379774042064823819930039915299128937855811,1897362867595513223317782240514007065697794808674380430900172240744760117841640260,28272963881130691590455522641590735674903812148031751971178884219134196549,51427510455061775077000456897533043499054214010974684610575174,421297179686634826087635329245841687922813127702607776943659465543,51428000949423131152151248495546828839217759638943697248467785,51427510455060678906149186927999869898753617033516672819149644,51427510455060678906149186927999869898753617069580654210202445,51427510455060678906149186927999869898753617646111775257803598,51427510455060678906149186927999869898744467124181543326366543,51427510455060678906149186927999869898749189490664412971580240,51427510455060678906149186927999869898753617610065386052795217,51427510455060678906149186927999869898747713751138514059901778,231608916922003560697658407547306139092151562022436744135426170700112308517716,5149771107591420057862999055760063633598905174343367510828332591889237,1897340247425053169235217674627531891442911043927850106448828553112938198909074264,231608916922003560697658407547306139092152227042003613808264627109419539512153,38874086666929442496045005450893469069265698881559737551982726270728551258,380875691079976754523119418759965123942577955616392486011051916060641079278427,1897340247425053169235217674627531891442905598081238262423753583281309021316627293,2831116606590828349276161099899951104748128524266176116054058991660718322508643166,6277772272346274280535789419921859118499080499078578322271,289508495666156944071707938401547321652107109152139918508620756597083873262432,28272572899366407420454033268334935469521811256142225724869993019437497185,289508495666156944071707938401547321652107109152615291110779165544494127692642,24103311170023500914320125371239044670147229537250758128123420997577481249082560887651,318456517975485992927600684653719298615424605319164120094507034860696479218532,104450568094744805316016860899411807213816789390306833586749155091630950141179010061635834036873902967,421294165647857081599174150209193175266861392585186977729479982021,6277772272346274280535789663399927808322840743963916516294,421294165647857081599174155653711046001876807999180696637771365375]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 5102046253397543793412316111932248789809612161716652408355422093768559793521652733402474691056765622941824528600292721804339071883198497335622371207728880743404447023183755650218509920409543116183603040605921156976577128628686153453580132910322721120329838750594942665440401209185678386311740275341649601082850795316552004568378564135321868586646319136220415586933581039057552001419406076417798118286125713721911951345968803171828676778919435127640636446610823133731744293165387582760489064715595967874341257012248101679774097641306930712595086082743203508097179114494721920437379328094647670231676504528262436196249678266233683258485569228587261276295489623111906500158123306513019178690222908470081999544789310091937238509855874952603660708012003954775071726116824318410298159175726655597996925796659717848568848045563254503558932395326646425496529926324453880430062329578273372503353692895631402371081343732954028929694809431452419951692229973306886856839238035983278079803640358190062132063244758328965345559439056409631146523044247901609589164233880063078352045313058290131921729486517048590040584767407952631250192703157581393917501292694485707867667008681367000053730082392591225300267048452102461258171055897936739258817302053960591098364173634666515792977413146544094775635297480586066297877735960285126306870934847096521493360540341588024336922604939904425501238962098751380107385356999026218161013169168284834011435085654739407161530399168170730007606511566265494329608490624377109127477735728575800155090645263179511910705174929795786990950211343152276339344791528249530005296560455574273605389363681741724245427727969474131862280332252252271297607943554065807571713564925133106150514268352900895849410275770235646699538812667888404515449129395552465469468481340889147112082382393615587908048482773673825710996815780108169858813962200537407707889731371556364992252233286242033573061370249415270698904715142994692321784206595070756684857314061957547735284298120662300850630539345191363908396191416034247243803587273258904434971540777440884224612951844261595694267344510763883497788178510822409446507502546241680371303251373077460934035341533669359547163699512244485075648182219361945206738723106350629887023306587982479768632581339278190079480128744080134428232693413769735518608820584095009291758463827453906352715702310758505567999720257519803073786813286919750387612330246768539869584763261480991593677020142790383418896392375562967542562993366756485339573070981043468576080614344323633321674124210155639342469544752506411095677050512331381746216597012361307091228173096450268609607899061701165757301014277760735856128227381278163624262137885085561634727314058162968572988765684087748871259647055514199399933192950332523005293200038093169330802820854605972921076591227057585703200927785976205725974036976093758914521688643584783016840616695958979305578124937934466863705573543667059235978507235275771269133580185431550198447349413928392934077639636152148281294485282389906077150161991599848569658295428619837529227525518034445)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93546096568499122269984922109870003439466955685299]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 436 s22 15360 (Replay.Compact.unpack 436 15360 405573710835671781187111721436922168719556066789816923575968030253499470076192480730667906120233975289011987442865497267161987043943271552707583935056155676111526911336232933597424510576361994094873094260101112462239689522859157954379832253518248009771636042842012224400302559911385051684735268981235706702116863369122649249139080651437111975764046512928347213223360495255098442443351279541130497611260615898836483002864014263426610384463377965302890406682984228844359243935402606776275560449675492665806364781235499556816132799808731625779621253349250290715696010827794883433828256607921943454853296989994546966184918481299954269668768939037923112295943230180766078076839859530393051312094775723018869623065978830518545808537642887500326037684564465234564537880692421802820758906545783501030278746697999764345455692187237134905092395761121454543256591455180832465191814368106040640342654667223379681481209691317186240593800308977904639001916557146491788256791238994119528766220213294764048647016138417859545335386645953023544051841182106000110145171874254881451016669004671615013316838857949900985422490055143619770263284985295686684080504401331487368560234775073286527409938228214589807517795222458763527639773158001997847581206597594850333913205371733470928264211146029553359348830706895723732608965238439916736800609975275290840733249593471598034984403094765735156636407999360413370053854149050435635131910216743543676854091503424640099981407091981891862302551122645562575610410858419275353669236612750723483280005442969501425511314482387095490797798426176733219449544611212880940790570362643684679043232853844508206684784920456815647967392983125398608768907108385513444056446324072072832937697761968303204169326892786474518697563196192238340883600558672471137294370515467056177312288954130476564682936454990023340478669051322652676243258706541515113873465572957530076363724986336353532863633168419116298687875494860744389175776418734141743332048978060061319125052016908510294822084612535402338078487125828270205973746919809504389090636933512929176585985555829685237926215079290695917161484061185389181787002458423197780928055439943573508315848957494094996523922820226691326479186813061790576010881548280486085422163454934381922935563975520120545528907620150016578797918457588694748864806768185656042626228392278481445184304363162814972390986303423428315583692974034699651094313733105419509687284754207633059635761848647393921899322949068713749)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142097599848663123483617675947208471411754079201812281160630272 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15795
  rw [show get s23 15795 = 115792089264276142097599848663123483617675947208471411754079201812281160630272 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 89 = false := by
    have eq : assign z 89 = true ↔ Seen z 24 1 := cell (x:=24) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089264276142097599848663123483617675947208471411754079201812281160630272 : Nat).testBit i → i=40 ∨ i=45 ∨ i=152 ∨ i=157 ∨ i=169 ∨ i=178 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142097599848663123483617675947208471411754079201812281160630272 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142097599848663123483617675947208471411754079201812281160630272 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142097599848663123483617675947208471411754079201812281160630272 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=152 ∨ i.val=157 ∨ i.val=169 ∨ i.val=178 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
