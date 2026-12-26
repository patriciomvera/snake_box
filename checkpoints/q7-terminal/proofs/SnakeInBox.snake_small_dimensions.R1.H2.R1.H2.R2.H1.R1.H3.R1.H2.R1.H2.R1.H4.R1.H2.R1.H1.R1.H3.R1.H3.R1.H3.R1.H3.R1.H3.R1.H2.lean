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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 1105927) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552966797) (leaf 7527046280383705464964)) (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 44532435656717))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059465))))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 1237015) (.fork (leaf 47830836371475) (leaf 84023517546404981246148614)))))) (.fork (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 1253401) (.fork (leaf 84122774184073) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 88520954929289) (leaf 119307817394327)) (.fork (leaf 119307280507017) (.fork (leaf 101715631349909) (leaf 119307280490633)))) (.fork (.fork (leaf 119307817394313) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590957988797898440714) (.fork (leaf 102815008792731) (leaf 102814874558611))))) (.fork (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 1286173) (leaf 51129237020685)) (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121506840682637) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 52229017165839) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122606218076311) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53330676293649) (.fork (leaf 88521357631641) (leaf 88521357631633))))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 95119098552483))))) (.fork (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125906229502117) (leaf 8412526040113556504708)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (.fork (leaf 127004935774371) (leaf 100617059377319)) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 100617059360931))))) (.fork (.fork (.fork (leaf 127005338427555) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 97318121824421))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 97318121824393) (leaf 128104984289447)))))) (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 101716705222821) (leaf 97318121808009))) (.fork (.fork (leaf 128104984289445) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 32438747504683)))) (.fork (.fork (leaf 58827026571307) (leaf 90068884532267569981440010)) (.fork (leaf 102816082665643) (.fork (leaf 129205167038635) (leaf 102816082649251)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 1417261))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 97318390243469) (.fork (leaf 130304007577765) (leaf 130304007577741)))))) (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 61026184060943)) (.fork (leaf 61026049810471) (.fork (leaf 61026049810447) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)))) (.fork (.fork (leaf 131404458762415) (leaf 131403384971431)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 62125695688721))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62126769446929) (leaf 97318524526761))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 97318390276241)))))) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (leaf 63225610018867))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 1482805) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 1499191) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 135802102669463)) (.fork (leaf 105015642742935) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 35737953558581) (leaf 66524279136309)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))))) (.fork (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873))))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 1531963) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (leaf 105015911211163) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224218816401005428890)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 35738222026805)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 1564735))) (.fork (.fork (leaf 35738356244511) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5302198343) (.fork (leaf 5839069255) (leaf 4899528711)))))) (.fork (.fork (.fork (.fork (leaf 5839118407) (leaf 6912925767)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 57729259987013) (.fork (leaf 57729796874311) (leaf 57730333745223)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107668906183)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 6107553867) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 14698504331)))))) (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (.fork (leaf 51132727140427) (leaf 59928820162635)) (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 121509793849485)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 53331750395921) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 101553901283135817486237712) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 63227757764691) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 51132995510293)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 121510599237843) (.fork (leaf 121510330785989) (leaf 134705007239381)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134705007206597) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143)))))) (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 103972048106303450790821912) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 136903762026697)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 67626341195851)) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725718605853) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 139103053766869) (leaf 121510733455517))))) (.fork (.fork (.fork (leaf 139103053766813) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 53332690001951)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (.fork (leaf 9371954918370892693662) (leaf 53332690051161))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018385)) (.fork (leaf 53332690018337) (leaf 53332555800657))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930430971941) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 57731273252903))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66527500755045)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 132506789404901) (leaf 136904835916005))))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030211084363) (.fork (leaf 67627280851019) (leaf 59930564976683))))) (.fork (.fork (.fork (leaf 67627415068747) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 131407411765419) (leaf 129207851638955)))))) (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 132507057873125)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773452463)))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (.fork (leaf 9372022478413690945710) (leaf 1974385)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856946225) (leaf 62129856913489))) (.fork (.fork (leaf 62129856913457) (leaf 70926084202545)) (.fork (leaf 62129722695761) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)))))) (.fork (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16443662547) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16309313747) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701)))))) (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693))))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905641238745)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))))) (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235))))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))))) (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3547567)) (.fork (leaf 3178765) (leaf 3244301))) (.fork (.fork (leaf 3326221) (leaf 3440913)) (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3522833))))) (.fork (.fork (.fork (leaf 3178773) (leaf 3277077)) (.fork (leaf 3326229) (leaf 3211543))) (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3162395) (.fork (leaf 3244315) (leaf 3277083)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3440927) (leaf 3473695))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3391779) (.fork (leaf 3326247) (leaf 3326251))))) (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3408175) (.fork (leaf 3440943) (leaf 3457327)))))) (.fork (.fork (.fork (.fork (leaf 3506479) (leaf 3522863)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3522869)) (.fork (leaf 3359031) (.fork (leaf 3178809) (leaf 3326265))))) (.fork (.fork (.fork (leaf 3359035) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3227973)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))))) (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3391829))) (.fork (.fork (leaf 3539285) (leaf 3424599)) (.fork (leaf 3178841) (.fork (leaf 3227993) (leaf 3277145)))))) (.fork (.fork (.fork (.fork (leaf 3178845) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3178857)) (.fork (leaf 3211625) (.fork (leaf 3309929) (leaf 3391851)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457387) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791)))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 90119)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 9664782352))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12080021511))))) (.fork (.fork (.fork (leaf 12080701492) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))))) (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772))))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 647179))) (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 86871082516496))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 9664323600) (leaf 13892714512))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 95668115193886) (.fork (leaf 98966650126366) (leaf 105563719991326)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 105565196386356) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (.fork (leaf 12885549120) (leaf 13893107776)))) (.fork (.fork (leaf 116561118134336) (leaf 123158187999296)) (.fork (leaf 125357211287616) (.fork (leaf 131954281152576) (leaf 136352327729216)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [8, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 45] (by decide)),⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 6, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 29, 53] (by decide)),⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 38] (by decide)),⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [38, 42] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [38, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 45] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 0 [45, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 60, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 60, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 2 (by decide))⟩⟩,⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 7 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 9 5 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 12 0 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 3 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 1 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 4 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 27 0 (by decide)),(m.bitC 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 2 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 2 (by decide)),(m.bitC 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 1 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100441602,5100507139,9395474436,5100638213,36243148806,37316890631,39464374280,39464439817,43759407114,39464570891,43759538188,43759800333,46182978195471,81367350284304,151736094461969,81369497767954,362875617185811,433244361363476,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,50583172648988,59379265671197,59379802542110,332092513292319,340888606314528,464033908625441,340889143185442,464034445496355,464035519238180,85771840229413,94567933251622,94568470122535,376077273894952,499222576205865,376077810765866,499224186818603,21208797228,23356280877,19596021806,23356477487,27651706928,23354118193,27649085490,55572729908,57720213557,62015180854,53959954487,57720410168,62015377465,62015639610,57718050875,62013018172,230917039886398,230919187501119,230921334984768,459649822396481,477242008440898,477244156055621,512430675628102,24430219335,398961164933269543421546569,55572861002,58794086475,63089053772,55033827405,63089119310,63089512527,63086891088,34536232497912903700562,178141555494995,204530908565588,239715280654421,178141553659990,204529834561623,239718501879896,204529832726617,239714204815450,459650896138331,486040249208924,521224621297757,486039175204958,521223547293791,521227842523232,486039173369953,521223545458786,21745864804,25503961190,29798928488,21206896746,56109797484,59867893870,64162861168,55570829426,32174977212080062009459,208931102888052,195736424386677,477245766996086,490440443531383,543217001664632,477245765030009,490439906529402,472846644777083,490439904563324,208932176760957,204533591281790,270505364787327,490441517404288,486042933760129,486042931925122,490440978436227,34536448719079703908484,244119770468485,230925091967110,512434434576519,525629111111816,543221297156233,512434432610442,525628572143755,244120844341388,270509123408013,239722258862222,270509660278927,244120305373328,525630184984721,521231601340562,552018464051347,521231599505556,525629646016661,516831405510806,31947657367,33021399192,31408623769,33021464730,31947067547,31946543260,31945494685,33020809374,33020285087,33019236512,26576785569,22281818274,66311590051,67385331876,65774129317,65773605030,67385397415,66311000232,66310475945,67384742058,67384217771,60941766828,302267762492004626020765869,274910391472302,266113224183983,266113223659696,266113222611121,274909317206194,274909316681907,274909315633332,257312835670197,257312834621622,257308539654327,556419732115640,547622564827321,547622564303034,547622563254459,556418657849532,556418657325245,556418656276670,538822176313535,538822175264960,538817880297665,279308438048962,266113761120451,266113760596164,266113759547589,279307900653766,279307900129479,560817778692296,547623101763785,547623101239498,547623100190923,560817241297100,560817240772813,560817239724238,543220758712527,543216463745232,279309511921873,274910928015570,274910927491283,274910926442708,279308974526677,279308974002390,279308972953815,560818852565208,556420268658905,556420268134618,556420267086043,560818315170012,560818314645725,560818313597150,552017925607647,552013630640352,218839483159155665702949091,30507002302834934255472677865918694,2317670402008590994683928187113,3723878398533908715133967536363,35421892403824187412718,295012731564574974149791984,2416686261896018120986900336881,162181069680248262223061613017412342007,2505817944281789580023870296313,164844231180938992736211820542949298434,2476109802223759500190707257603,2416686261896018120985826398468,3367337155829698736959615799557,311907879299243541086212359,23909610725211147211016,4026765578,6174249227,10469216524,36780085518,38390698256,40538181906,44833149204,3490025750,4026896664,7248122138,11543089436,37853958430,38390829344,41612054818,45907022116,120960507810085,129756600832294,116561923903783,116561923379496,391704363136410020340699433,31289353326164871090474,33650536567599693697323,394124871286943072905269548,33945864629959086248237,191337842970926,472847183614255,481643276636464,468448598135089,481643813507378,472846644646195,481642737668404,226526510551349,235322603573558,222127925072183,508035851194680,516831944216889,503637265715514,516832481087803,508035312226620,25962752060549764190503219527389502,2525699939344351588937154498879,2525699939344351588937154597184,25962752079892577304348280902127938,25962752060549764298616001279267139,25962752079897299832976133247766853,2357267556681259372349974155590,110874169673,2079965361398734984301899256139,111947714892,86177911118,110876397903,3050432971794649084212494340432,139587144321126226558567657786004550357399794487633,295010370093067964573847890,114094936403,4209126706414113260082641113428,29856974723800339790458176694391125,461828554846805744978694487,461828554846755158853521753,473913975381508598435877210,494455678061052546466845020,2297839181240535331792960917853,3644784427818549221701916823902,3723878398829110705291095970143,22068380863841420033864592079065440,2535592586705838546639310328161,295012731600610359648588131,4100197654363700845708936089956,2139382855178826834701491671397,113021456742,102822875495,696982703006230876627884922821027457634667,2416724952245188803111183749484,116243075437,301056917940763964056211823,2416744296976998214624686018929,3793203039553154290014651683186,2060145021258005580073207730547,291385511383846930658562423,36750364204313750999417,461828554846805749273661819,295010370147117758516138365,85080409585223917500413821525277938046,278084965896596592349352320,291386101679666085457367426,3060342529211794655077981491587,102823137669,30830500685095895032031022117589384,2416750342639168027681126224265,102286266762,113023685003,110874038668,309521760167592166357209485,309521760131563357258617233,2535602258997767020459779199378,102284431763,3773395991840173693419877044628,696981374102783336584288512231770890441109,110337495446,478750269027835068952154519,484784271504135513069195673,102285480347,3819501137640591773,3070237586602510439716137669022,101211738528,696981373615926277934134157719443315626402,37783490022612003590565,2416680216824144127087138705831,301050571450086497807700392,308304126367774272855937449,2525627403204806843238224007594,162185370026511246986551563982979010987,37783417958417406103981,255110504842989654262878638,3783299521305122794240196153775,2060141394480546736185683612085,470287788290532664729211319,105505984952,8600633083084023788327799076557242,470277161668759962972721595,67797605706495997883648211980384342463,301058836672367999631790528,301055294375075096216506820,2535602259293131225968621687237,2139382857244862184151906390470,102283776455,1881890116753464537387530392011,309522645683402684265075148,221259696305929518148522445,3723877189608053071708579172815,70456386216624327301416111297609929168,102823268817,461828407236833154376339923,3763492480381354750471275680214,309522645521242297663721946,10304702164991478401066422056653275,111948763612,37192869928888724754910,301056475002715806500065760,309522645683343297752044001,2535592586410618566281518387682,10304702166201142054406405964435942,3050424501049752422387882791399,37783526058004213338601,102286004715,3773395998924588214412358717932,111950074349,4129922732009881355041239863790,3793203041324257920268678074863,102284038640,2139382855178826834700954407409,2535602259293131203978389131762,25475964356764217491936660864537076,3525797111177821447951515521525,308303683627891108053062134,193449531919818659144962551,114095002104,295012731672674566863458809,3723878399419406515654096589306,1881880445346907620353327534587,270832000265732524266361341,2139382855178826834700954800638,20608740716741349701470355426054655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2486493649076080168136902333185932034594025713993662915085242702136018927524219411533848564859842247067248867548931672933946144127790495381872602266081830744718911433502488039411377927009134450997559471069950523271499818741983796584728255971136599081127918876601777481434014771563872093121360526666877555811859227148183164325982758199695837903215259322940000157215696222215817256434233319424295161718077877826377182641781197596976207889155135193658440436542525775855688984113352929009669408971854853985284165107349680290524870102950171747514959923031750262447185728229768957552795497387428149527488505766924135805128439915657042334504424374730222935327812579410894581360605175102786148723312694528403267853007111808535645760775031956831053607425590273257715929556263784635081627213221440991878278744158559988765363931803819622022081079222997165982066040849047725931168551355403347833650074962385541675830028218831050604638326217587212743140640273305578644756903190777123655232609751643083036943948281434106562332716593609178639536628010889148310441283290438453781220394492992891131915911449784077842778239825366755129483798564742283508825279664270210045225710319703909000833329040287595540926646983283783881042620079456147992562121197635486943239932215826024554754723999719263772823727108144594468265489509851566075023229833734816982611802207426643606917070256224312308626647510805570016409879815981202839326030201895072687920512130680663823182485890675852942949486409946356278436285289633854039580001254514644543726590737139109457862218238420598757172564512310350401775550165517473659610751452480382654767309358614342265617677568943544311750427941995741678738771252349840307431028354810370136106428878966508764892956253869646347516154446010191609488669101979222144390132224245231648752049320385273740099860796525843107536190940319151681558421246427030043442953741584598591121426966600263767147915245747091201882872199851956886306158935804826233710747876967444315437757410668545499787054968067043281662302131452668590956667088972524661016067878532838625233858300991653153871673140398957620665950944755870436431908206402577108203679098611858158753576123607511481411460090551109466137463018084742706363712323576876794088862051534899744262293154050773502043708388776213025027095873009115364930063319563877795447363584665719830120143643549588651155853939851080125375292495323109292000064390947252089700462971521852153338704507230072410994693715255052665618859717103653179356564035724920502487689093336692148713019185576991790447197410139067000566384961439895615860399248139449041664641616889054695612819922649080690643580447754159999146106911274046037222005206190058521982594498727687572756355918329504834827260217069136150068557692311956420381806690720467614527814913384419880448560219852665224454295089021738568485976960971393164165514289764549239354457728672561531881774807346451694140700920593235136511332881952821032214832565147851552753604032331750943369510073680979236793243926412173860785559168083034374014043701477226444476873049617489449074238014173842334049797797411746942103696337654776508973030984124275139604020294705505563327090603135368149239197940587267281970656787227965479732874478782569454854430441613726135948978020210189116693049371096825145363120375835076125605125467871360290344550432824403859187068560917437388509176817582856984237113699013640579746915271105276409764917086379917380374083887744745413133852753106885775796423476891328925314691392192401632531010916297292535736659849146536334758878380755735573389957319481134118146799209540052180482803562762416962601367137945401446752147827792284926194462908593369903302449881046247545017714493138821683240689067315809365869446482644128505433386886730794247472354550710845769204190269828079035879949229154501357570904456823397013222780675439328826431012931969779526879644193274930138048080880480793034511249772112555074650293500502264110600409438572659471211025452746562187307281324397673539117669865363484624446840955722290299691256870851914904409085097235003810684388166910420769590021988103709876665090886260862083688482723070767332606690399822044109705671729574929474204253252384158771140276650637281670803097460523663746399080401551826031533840413531867986802130725346070682291041462943614511528729615428934769675294601784121158974467719176874415384340861986086041401349718384308043123454108941336810375104462782484468203522)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20608740716741349593324569265902080,18174851564303149142384928413913602,19472925778936856049552736868307460,2466266734841771506305476989448,2535609513438380752900200043020,297430878405763610013012493,3050428136091370625695795515918,24339961177118580650671964993720849,24339961183164980636176186984206866,2436495720376259463441191571987,301050128710203330052002326,2476107384224474260748643406359,308303240906033336071000600,1733320387077744297390018794009,309521760131528172617110043,2416735827707048368196607939100,696981374102783336584288512231770889916958,20446481439912136338078776878895647,3763492480381408740881655829024,302266581756288516842918433,37488324078818037895718,37487819638276377055784,37193104116044647141933,3733781915305984538622387294766,691534197451538212190534726467527252087345,195869154644657168963539508,101212262965,29856974740725743986936139547644470,696982703330798953933988280747377105998395,3723878398533908730519077163582,30830530399284500837764638853993023,5397395638355251557166957296275062692178432577,571742174276351265276242215810086587208260,301058836456188620449813062,2357267557714295065874019062343,291381673758449879160754762,4594126867935236686,3773395991840173693417729036879,70456386216624323759461067773664432723,30551177281039104840277,372358007887384040822149719,43204940494870398008804077117526119001,2535602259293131199580342620762,115170382429,37783526084388465644128,37783526090996810486369,2436492093598800619557962945123,461828554846790351815905893,37783526090985535410790,3050356800613450082208637424232,37635916008439206875756,30992789678531565930422283925426797,3783298311641415349487571767918,30992789678531565876414272769593967,116242420336,1938453072505124126963317885601132298506866,30506011840789780536677421177148027,4129908215306549972306515071612,479948568225676996370371198,30507200398640320596599042828145280,301058541254246842370396803,30506011848043778176238361639555725,2436495720376259463443876254362,101210690203,250275244286140389312664221,479958604479581744309408415,70457359891139638563532955323616924322,110873776815,696975387951878086046353748768250269405872,3060266366442401038075685769905,16795033614405725789922482620338869,309522350067030755425424057,116242682555,3773381483992360453135567295164,23204007592447390939370031166296765,2832560357779561272978568680128,1938453072505124126963317885607733932200648,696982703574227489305465605738508566008521,30830530399284500837764636974944971,37635861965243678429902,2535607095586705433272448357071,301058836672297609680687824,24502240263406274219370601326875345,3773395996563116707417011786451,3783299521304960605267365434069,114097165014,253228318989209752806616308309103350493,696981374102783355927101626065835537732318,4129908222390964493305439720160,691534197451419366315262964140858274222819,1257898213499594034883698889446,195868859424670205243167463,1862084288150113367563436200680,276871759909884336914338538,3723878398533908688737902826221,3109858930269051490465220039406,3763492480676610742045980365551,2436495720376259463445486867186,28558900509164714133691707108659955,30506011840789780536692826153063156,295011403236850093464883957,25962752021863695313052498836361974,577186692633903738565231746518846430974714,2050260846856303707476844385020,2050260844790016169625061921538,301050571432061101766021900,25962752060549764298615999131784011,102821303245,3793203032468739777818262508494,696982703330828645146361929322973008729041,93547345584467439920049110304381677389027321746414,6277856101524169478348731433449625216297183040284699038711,2060125676673734074760981287928,3783299521305122770042350048249,3763492480381408725488492254202,6277856092389025938023411555313632758893899894204497564671]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 631742095356220828100795778509752018092967237637416594197419450734775280963524704366493858833908930185913079364900749832233631904037489548259696691578311399772612148577563974669285887323686497074362927529973458913358151261635169915392082380790985981048913051765229260897638042867963510969717689326761360311592279706804904978459418282088527580260370397208752695571840521821198255787604820530578818189409527166582464318594769768832467127552876622293468285033000576351571281413240980713503188912017760394381835882788841617265297553603354309822792980309357688363328379185276885094324038769051437441665538962098430041673516853956609706697592077495211639569920875063822753719383553561957647096006331944078090617156230562382075777294423091135852221457871947722585101528692436283888265163895092260618651738513551435845986133815016812639261300908990127102516586329904828588087357923519336358980872420440543300868001816087745740807586905243938260779485601818844167157905726844448293498584430087085091859243965782059211012778511643606033271878282956145400362267234226258141505735074282830865870745551787003924045257600395965925620552763571483315985733429452287648190057105825018004581483158135727788791635099044403741311486153241007801520600326138504452154512832118300194638778306120651359303155995474397558625488099508722388125625970715161974818348187879053011498315298640807574236155634535458627372588236822098490340154391179055552929609521240199627961753374899001577553599226986902723976052271546928264501371563104646846311358433010702809039988161580404062412449086545114147306880639945438686273464754181284135810268799625129958447554117468010828244801091578852088169843899002529377691002881442341692448120274744232919983636347053061019905733070231020464304179409534828006339108050233618854890776246343889002865060755127339178769582321993478034975341421105469495489250394094825041087153459100147991577031881041493245601028683529935721158152891783195212821726830653151779990206788310389450361045512655004740339342628606002932292301789848159812081300239160187140041097331254302273565523725558653052827362165299817064738412874509415014090114146143282818971382015816685783974829975600189031447112223863536931029852595011757025363979209599821200503484403733985731859234309453233556711208675692586076416756541957216751683604999893783265230449283515404793901238908510450211094504484929522677257955262412148457523500301284546411307161559896669608768961067301572627691105326475608354338206788564924333673809280382308983585582616384638914239162907304726416633520124824850695572770661552002207002931994273508244218457900666713799546484065761371712356467284000552854020040104700989744964150613581256813961839091282847586964654583181191130005907280065455982555162811064771052036613218484528211650435440933732740607883309737283623331650377946695864430662218201785844026381068621805075572249137979535211692817397449899505291525790161146884947806586060748850070248148291809809495041727545922080665989804317372195745576315195013468457496384329659672371303466228494857427985973363285525434916755098298679321577080606885101289843717912250403713805834220211045583769510186487132070555112578606982300769461661043345293819604142299204724798664058472901621862432708617208391310303330448533979019863803105326245575808261693)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [213351479155282403686396023352931914797,250275687008242279992562738,30506011840789780536712618435154995,25962752096817538850997489246409781,111947453512,86177649737,3179160593728676871368181158986,162184964378319173067663356096038966376,766339855027957267825123480872036522536881962005992569,3763492480381408776077034001530,250275982228220416476812411,250275982228220416477336704,2079965361398698948907810526337,3050424501787622185336264856707,305885979580635437107123350,2505817944576991548191839917230,114094019806,4327492739265791627023701853693295844529253028669457373597632304682232,110873253168,3179143669062061910572315120946,251477971261320859529287018,2416686261748444168396149986667,2505817945167323387350517880231,6277865071855085699090940998743335402350669695947850028457,2476107384224384171163372852650,28558900526089675536221329599468973,2535602258997712979467032630702,461828554846790343225611695,51427510541869126506318175392136527164680488689809046919091672,2416716485041508486718147040732,1822468994867658184605565195741,29856974723799011120428926998320608,421294166015667985490125173869739506224349619473403101516014196201,305886274800611404637607402,6277772277827083831935440340634734248499149908243977246194,1393958760277942824848657805214158786893302,3451289534462785825819907122915648748263103514928588132893133114873343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 49836724525275127315090080868171153139930047439702426972029371922394040450318879372865579175386227493286748828158964141398313900589134480275270131135537785853338376714658126581682555901247148381596389419126931171667055449328776180565362365583653676561620523107816465911222676182599533436565568808143908608295494797147812431069874119886689119873515211420148417866352311500734010296376787469808714367318241552221885643592925987937133070847605942602161460546922847472410787745405853879762958428445325004755112594303040235262953015704491357729174683388088394672063764990040343457093119413174967187925973314483343170377604461588501355793063396064538623880883857712306416595885712847500074494957892894862294095074509011734179342039451815534775186059047000869336357689247818294424040717975224762320019398529463200313518946440834679745455251541437625981215214780651142868810065230083132049850448998396000185919094930325740253572866175621184956065021061191458940697137400700679813259187448077808426691200010128756047500977300312898396055039915944268324766195408033129202695570263830862271597961850543222523496717020616795611017357609763639814382065407822443874761017501357934754340484215152701652248119709004494680401215592770811915263756553462313769616843769948976429627466895467628602352235446249738384851154781062846953851464703996155859137682931746574235772438985043287787508674898984351564727402400412960048841970997373712891904368436309304237003369337393198569564782933175798704540689072171882687816196927884945417320354605244032621960780538765818932716817058001285070881875278475686077076294939160845847641670440568457108131164197528197346673394188685214676885758028241237849024715896727940867070987053268100572465512260144010879235758948552344938911598007269388127574767123946124554784122342339932409567392691800724533428122474071337945198811377133340219680870099709112690682856340369782321286690790039780045217479495216978083734020742280487984111213785258593135015985100226109816239370669639711694264966404198111760780977316483581009602842203401526472551162253068585137948186783202440989836070625730927340657605436559533961372437043760890655871588227878316832709374200158395461829630255120627695864121553506066092823514179584070018546700902939455841976579842378346993833202892634985991257476626336815781362734777784877545701153064408329753398472662113604819831889035646392403597558001176896399690230337304673886301211444388868234435080142953879217974815299997784162635530753981064545032257353702933895185533934331402866961954479607203134922757037740574545262774544316775350066431077614408352184160379604312375293641823850122223708331479690928769440164869957347360306128490792402779260992057284249247943951755878535507907773707445771343358399650225594021713663295577566826593142528825944646986030642460462188032911195883804586281202418219833597867153704567092472701134043297270504780957519657101823368692795206929696072631787571176894218332722076886243826798406777752368414299360459170843472217507754)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [766329623758188944328056682206388458068743885281466027,766329623758188944328056682206388310278609710955796141,372366714822651027402135214,372367305118461386107786927,766329623758188944328056682206388310278609693239056055,766329623758188944328056682210016416119208490216888002,2416686261453242200230059415235,5397335743342004957008384139956039195459458756,766329623758188944328056682206388310278609691628443397,4209126706414113260084252514054,301050128710203334347495176,250275244286382310325524234,21156313017846269381512817611476072607447180755190234591639766648260938900148177653812295785145431212287807240993961603700735]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 269633439720997226573861848382191890889601151386741345184750103981509968104272066280880732844199752824593115987850203265107555929233522949127067452399120362686346142551513566522882863199228654892982837962563044703091927247814727415680092927445811327075199648549961741983168774707437478768210091225756229971455936846305231488924007904172455992876286888323097229576472363264288568971690735020741960958711446310719390093548683037743933491132276288630811154641034036053807494859703746497718544387063670438256762425284967652725443361791620561520545641565226051428493586526502766631346665107220865437675418587976601453865641946048088607375882043755209347240404933826773553343504151734762919861837421495247598459062994197352612839036047846222921734853572863860435433715881065410741902966283947575117926226750231247927922623248979945965279712917191469562659490644999574631521048014999191952331562358874606135931633907183419896143583764017995580950968067638995988321932748411816946030836372878123249252998715227253405885121175700209602677554498510827398681113304368975580372309151832213144912939134935259608746566786843894286122913404596834105488653444585386240412944463900234996782663652272583685654993092820887238638920247037574461200453898774512490177641779111004297877980896723912688339588875162567666813129181940480861881279989730876655866050587236163430979499034279186065651249158417161649203386832731569127695899407428741141780248329071688725887882607474603402251217855967564058514089315402985210662494515398593369075562791017745989933868674119149112825395946148889364880771483738765658317796467279371180371566855705313110012282875821858298913256895680842133780817519321839896466805256226581221085045284343787904764653213307861620065218986558476791215433158223529750625933620362256626554855862188076392117662827016509634398118631565706169013996811650028590178885358501900670012578507162191795097859570258487358484765810429776676254093825486385100365516832669476586776065669893639133738086541237063677860173194884956365691743307753403019016225573158212349221343780068710768065820389083178696584771333492129398563287833587773463693675354064076908683355229368507566769806697960160713293166455909095380211286064181391175122919683344258141333841016785939061178774864411102059535121544592372072101091771216606764857269001026282184460351767770319967966534159478648420440391642976222055825241890947090334802920262467729438033103067820293533479395091083525201006841644068010267168444329454761779266693344170520180719785134357203292687679666420597896168896029279838353264723062591835704739902535424293820807819632597169188674209631302396227242614168340092831632694283767467714721987818743935131248860424016921630299723422956201533709992103737226353023080474098229089128827729878461)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25962752021863695313052503131985943,85080896313544063617944993504364599349,67797605706496000835523644320311875709,28272869506508619188043898644645116298174327804259006412381386424465135797,34831632655246777522361,3050424501049698372594478258363,111949289660,285340734711801393967175870,696981374102783355927101626065837685217472,83086648750900355681845256572353124546,23204334447303388507430738125691079,84416120135595684984141948115236296908,489630011036498777707059406,84415795448678549124482310457865509072,3723878399124258614864468777171,32470161148251430590677,9220223581589710578770566136371729792775702976441353771227,696973397761173752458366480077895551162590,30992789678531565876407676504611039,84415795448678549124518348053125011680,454574999821002989960435938,29856974723800339718409370964760803,37192743583977506773223,3783299521304906568672933288168,26043881735241000870702729293338863,85080896283817780883480220993607145712,696981374102783361978372380764608531011827,116241963252,277154422952952319776017004200585206009,114096773370,2436495720376259463439580764411,23909826915584906828029,28337117550869238257919,29856974733472189105270564448540928,33649779844097590302978,35420667275173707651332,36601258895891119216902,5397335738024768376079646152432002429725317383,2505820363166608626787749042441,166172485690399667443894345174160054540,696982703574168056086794538922665426524430,5709671412661668118378207550603078585323886863,34684040540910610684179,28272977344649983928787143164565974077581596129622978162222917730784680214,33059484033738884520216,3773371812585659403318149388569,4540129834176256284,23909772878986988362013,32321614270791040506143,232139437269527187454073120,46773628239752292384026725968242051041035694512421,696970071039894946381681397786508253993254,25962752079892577412450068075026727,2436488466673677744489534003496,37191554706249824999722,34240472037204135483692,102822353198,3793203037191682791817545259311,3773395996563116707419159271728,3763492480676610709047746140465,37486702611429177891123,470287197922664710911760693,459410703171527897864083767,3773396000105323967916474636600,255111390304730589168867641,51428123567030083538162416319632705177124070358649996569909562,51428246148714055180535146011594708207018585423625788853754172,51428246148714055358941107599839693339304331604812680901597501,421300192842632296295198979019501359332492561793937084602402642238,421300192842632294833697341688598441128807729077654064946470099263,421300192818097400403076851508982482961715767401632962242292390208,421297380676519947170094653075320885927161353546393842354830612801,51428123617913723785249795569771009500759758700946652782827842,51427657670423073676108676315912876234418352538831322632067395,51427902869707785519728870412537491761829461415561203077781828,51427510547859457323582781199892774915166605450817220961016133,421297581396640939651289026071973718465012008278284391479361575238,421299188334685198641564568034066059627614530481278174272196876615,51428246148714055359060889651533024506817006549912206215387464,51427510505950166497879609010085562531610720068496208139032905,51427657670424170382156049654897730677971564839953463736965450,3451282952243910015712928849321220925477673130697310022453236495456587,51427927416580318630345142789472930700543100396918237576993102,421299188261110444345563167567505828488981146239416838537249986896,3763492480381408751883483224402,20203716526246517828588604154878291,34535439789602838223188,30108185121534821669205,36750039967126250625366,2476107384224474260748643506519,406215605132538870822869336,340930363831955191593769305,442485446296811935570008410,360275538129070279925766491,442483380261475680100227420,336094070185619924984600925,324003335781555780356020574,423138205676134613663029599,285340291935918021595535712,308303831273901288814713185,2505817944724565500779637283170,454574999821002981101967715,379621450313938522672109924,308303240906033340366494053,1901697158710340250883289225574,279289906697023172663089511,3451269786600415322091352139998292446437469382327597823113776189577587,1257898213499540007081870236020,1257898213499503969488221247861,3723878398533908715125376588150,3763492480381408787059264887159,3783298311641415378067088447864,8600633083084024328786146398640506,30911660032861337989466484223646075,35049271596843900279592537636477308,84415795567524424396280674722102876541,454574852247050402700892543,493256788495342665231178112,493257378863210619048630657,4209143638755366494641562392963,115167762820,115168221573,4129886453165805148516367047047,4129915476241102157048018442633,113023031690,4169524719433412293938318612876,116242487693,104430672270,475112864947218479671548304,475123491568991181428038034,106579532179,106580187540,484794307758040261008234902,109799381399,109799250328,109798922649,109799184794,109799905691,109800364444,51427755750139150773038903741285802671324566602346093509777821,51427755750139150773038903741285802671324566602341693852653982,51427755750139150773038903741285802671324566602341690094557599,51427755750139150773038903741285802671324566710436882613180832,51427755750139150773038903741285802671324566602341666471123361,51427755750139150773038903741285802671324566602341692242041250,51427755750139150773038903741285802671324566602341692778912163,51427755750139150773038903741285802671324861966428453022898596,51427755750139150773038903741285802671324566602341666470992293,51427755750139150773038903741285802671324566602341675599042982,421296175105139923132734699448613295483490849754029179418742561191,421296175105139923132734699448613295483496896006440731051325561256,421296175105139926056273213773920288352293633971397562881524799913,421300192695467821194876264147899929787601075618050341007250594218,421296175105139923132734699448613295503308772338285273968020986284,421297380553890367961894065714238332753046661762811221116030720429,421298987491934626952169607676330673915649183965805003911013505454,421299790960956756447307378657376844496950445067301895308504897967,51427755750139150773038903741285802671324566602341671572511152,30255578934535570725297,34682797512225863113138,6277772272346274280535789419971391228067432323763970415029,6277772272346274280535789419921860328164355321872160037304,6277772272346274280535789419971391227919786293789046774203,37783417951811477477821,3451284597949457225024805004041860681750258287586061602031408176863681,2505892906980683546669371759042,295011403236843491831716291,2416677798529620899475105159621,276876482852898319552911814,19797969280834683930549271726266824,35420883269812655397322,28272842538332621273813875725525762631731655449004565722938536274005760459,295012731564574964215749068,2080038451905889861829583647234448985889230,1822460533715320677875036232143,421294165647857081599174139317498977854784379901866661560234449363,305893801810869576514279893,291385954105665107338074582,51427657670423073676108676315912876234418352718984108920183258,2416750342639167902335458449884,421294166138267627663225431268437735331733333191388352536628337118,3819512132756707808,231611788749521431574341259949053557948414754892112200292671560704322967083492,2416739461273719756116578146789,3733781919733761615448401385958,34240472021809630517736,51427755750134034982068582079915628341291422383385746974611945,26043881732822558899625518589286890,34240327906621554661868,231610021632804522939650677368243389375593093024024469784616035156371190585837,25680461966938727684591,504140958497269177328212464,85080734133505068915752721102109678067,421297581494720654266884318968496173187764081776064882194649618933,37192960029468036307447,286545674791597047582169593,167502525477800362327216208234809530876,302267467019820483630143998,4269878692563687935]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4687593431302215508906028108767127406891626243570755374434863132271918541404873607084281200191906540557455889487593716553787192399940184864476330624666845349376557753481419890127636021169016706538530848964643130232873862120999035048900245339518136955027429441194597620536120227490490175242379804427921796016256523948948073344239436781625962452739567459982625977324169366603565496125274959695735474551201377170903055087662473669689829417036673103439112301491997185226088712714393231284888636249076687673233353996188102494164435643231656812125825809611209889150744785633565732488045614265241894363696566600825111867312994795256887238907443567920819972236366726723718933571653952542735217812875235499176752702237903649344622717210698326265722861868409186496004108723828098098110617546919437732534442706581774109191611597732340980696111725425296532499453694704752006069307922377830179370295955399733763601120693706652013787061573391978611068522746327179008773219500758146724068744051068198077811386555318031806929128246339799890325042970747154468845191447970931248205405775497093211843566513120041813500164911976953745489232159423043975987870753385555311239600651020417695244636819207299890276418133797287387777355967921371688756993616151876096303780967769959711311584404961198610484459787521973081143590667618753854427383282450685127592260578263018210520277963109303892741451567547890852577188036185642095538714750695986959355013479235845459975428420619083136821947837554722430276521892373929653523860143297908807226492577194247499163042754870839079782357742468841164234219976484899604238901183363584086113282155922759202924055860485049065739039464405908387393818511866032687316174877599918176451973057647710905119196980800185593487027577427280068012704229331770913525472603078301757807342118737198585757044514380085439268510569789056673518541857792867558181090599641000883034185417624804992775124231159028674268880863118005160026003415097962831152170506308828538988499277316945892821935829897995272160335081909967545609255961531443003516723281307521535442235267419548898329652766086165340526498755585828843799076796759584636571916543230665433626159468541473099034907153199247603592034599292451402588050925825550738661133782954416855970704519840724277387477486178365061890784534400943611944973750575200236298388169185354999616162598799346002324066639069087787149712723860116063584909334692387162540572564567187357688957419917147669528238287271170242074369084702100726655867399561256489217799014861117424950652303307975043305967752112739794639161638329268456596286135143163723928927043908348709808471721630574684982371707626275839163828440615022920492892968912099717637403299738968720233764441277043184169250187669955992884153937890709355577370360601203255321510587147641034856514588137061901662810985633184572830242898525111494187103770612230383832720487910859179719829985717903076209911277286160172072840632231097249305809885311346846638092709268308285289275861519889709387052219811674779156933592812624202958648003964740070014359672598327336918358388842521023223620249855813735616474895996297119880245554772286770144883558576969518905279339454460324372737949368340186589880040564438234999061389010120473084726891168163033798478778187586787411440522825609447882027172445533743454043601138832093277274930831224706734135011367272608042528425251151124050607825808855735657120579434652069081004421852918835708372081564856859409224721276049678098779952743023014211124596621198591084792661576037072171765687549989318971069266886262374523622525936441668329858583143247204273478811525599895017521300070464252366888876137512)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2416739461273719753907621894657,2476164203885642158507327035906,162184639830051325739460439622682810883,2476109802223759500195002423812,3724005336778040008708385937925,264782796933714012697238023,166172485670591416561271010844742588936,34978161647371867462153,2416739461273719729718365952522,388084079814264776556419595,28272923436276186159383561742601616005545027228157060764098560460804495885,28337333651061303843342,169497016617535866885980766130150709776,166173297343346817027320409715485776401,696981374102783355927101626065837685742098,19797929666752836502499743209003541,3763492480381300689674970962454,277154422952952319775224271699651992089,85080409565402373451361176314947869227,279811905220486822755186768686405524013,253227345304788505297110627480798632494,277153449228916991009379161167478528561,20771544701697615231096797038844466,10304702164988674459872449950358067,304682365432396758633716276,3842681951956134581177951197750,29856974723800044570495395517995577,24989077562165678022353925388540474,299846662153940440689711675,51427510547860553449810779377081427678791142663081962910423612,3451241804987245212460434638513710492191826267960620793188434643950143,309522349868830605951539777,2971262829455368706821523380802,549962108708018707482251286044621739858499,17039076246625870066642097822865988,30992789678531565876379088396982853,36306615475246240864839,51427829339858858878922329811173063599658352238951231904979529,37783490024808610929227,309522350535433726526888524,95841589837,3060328028448395935792596392526,307100218566825491315858001,37783526057994817870418,2535605884888971500864774478419,2292346735076584550212145894468149568477781,26043881727984345999176293940337241,2535591377779136125314677611098,19148892559436573398894741836929627,317309547632615659758158690172641915485339541842369120,3050424501049698372588841572962,593522905270037535316515603550956085779043,2535588958451757370159563676262,483583020178604684298754663,2832520458062155433599218326122,26043881727981984815934859117730428,183443280986085054783424260130090392194,231610794817167653731654880164770168035933649885808961484380457844355569719947,4040787420632753455921579235981,1125473186273193690495435806302118689965776031868656273,2287986436843855914930518727314,9612937585880030404177053209725538007038655396531092527769,117291216067217618419757989511375169434893341104813,3451287888958547314579506017195779696199774713678124417776504578415280,380168002392596665094567311982422365111180523290696375,957903259762344125062018784144733328429702755017267897,15543218844328203978258986133860303113911317492359824897483848313948481197249849105085,170161630486613643551373873888166386366,2069121502376488532258625379062502541662943,25962752079892577412450068075027168,1812557014286535394409430162154,31878856399621913287404,51427731245178466383556516215128869311355806701289198683855598,2436553755900015493231129434864,1822468997229237788991648176881,421297581519261536835355972132476108880235318862086160093780810494,32128574880383984559869841889368834,2297837972314715717163786214147,11419277493768641373424431439905300105243663109,10705354159050819778093613131501812223366929163,28272802093475101754897360016859158953060702759217214085015455512311274253,213351398025643981552613971003437980469,85080896432399607344587011642351164215,691536856150918708141710012686691271154502,1043080797142365679985193312406568761952484122701112869700600167706458274504434700645420735382,7847143503971472795581311260192698405868931978357143215002,85080734133499023252970383310096604060,51427510547859456342328213728123850651333455177482655254354850,2436525944407193544710496557987,10680978260401692777629763983783621126728527762983885886465979405083867994454859247815497222167470,3451269787805790494785805603347471144245645841484899601727739768773551,10714353057837956997693420564016232926342889002388168036415421543389491907660302503388576405167056,25962752079892577412450068075027409,19428586275173009270746409571472309189566050653908276729522016303763878815699800398805,154205295978110067628973006388602608598,528258390753972899834599631831744753721329494688793443779084262389,10680978260401692777629763762914251473074124970401348986835837144578384229351193620521498327358463]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 779757999183863780222439181786562445607848388068401274031559231059282757022702026251393674992633883359004144565938467733694210237972032441985188302320714537085459848096773942926552109183467552495260535193224191373591622623846910415859637659195109935867582423208830684470941425588773198879946659018661778821068291046912908775019765578804665544896326750559920929444066791611827131964649696905526089925217260044186361194260193941551370194533014958225362588000860239994175443558135235817696197600948595285997687866225005325555257599372106347793415553038148745843526766692121636746381908330519605363817934598019555839986084219019555172620321430569124633099691445825139040799874035398078461954107231841931782717645154282296002150180918224693714190931932686863984648013676570175809538468121873235174060950935243020537782621509951748991300164811832995679164727300845616827554997329147311668888333553232007966229276022066246417907493874021508716997311250538772180570985673084190737120327454636006993511201552528239087479440746285746899095281246756621002211655553975022002889556643799650533248149758956800404718914712885942785828076585338275804139601151687202214158194317905317010805889318530812353359109715302555048781184539557380428447894243357247333687493392924417565205167444805324359446294746960348490765293989090333369003219592504319635469989601670844213577741404062458778830493215162142833628812956298259557404882566483083637715517238186330609835927555767308810896616540859913279540125978961982764345756670764227102603571110862069307030144037212215297233656524986758121929984113452743595713956774444214262880637632058707080366806266025549101784300996206616676933195555531102846039113509925364120635764942342692834259404377877104578629412999136246910868689690049306910707652836202121605905452443460388049568297066608818815669693345811070895871367496312911963991396064296318395818022548554178429775618905499548595700551421633177875622349201845230191481196855936015807986631399106738099301289713886014235866840710271597302906857750344244171770727675424312243325833613107612327653876683836389149430487643243170892663629035379054989753697912854656133018744651455184592532731268425244369774509409753004437296868926376866981484654869928409382423894938518877973697961271705544745592414432931103619804336891936375779022960788502903331578908102779673930153527792356465958155614254385009492060231170473873902799259809205035928191369557809466443519694227692046232518631247831365751157964562580760860242272698698235679748344984789613924143704870021174269112543942611450080543039361576871464153587049787064359180935502906554706201094388855308807264682073086681475599295600707187165565412559542440404945132641519062774421949889534685505111341123843695454129862032723942325833852006511813263695325424234556530813108352819467656735928258746602850099509055589573453554827826389449663304356675890739243437563280888698075945651373732054205995474439228259984621915737074517622293074797023897047363612792918964120739012454546005948929430648694347859560121557349935025872697132295165511762944434987161475107276502110169935404749479148013423747293250200636839168762415740290276485299859751493)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1897352916602416495988341017546814769128411560791531420055568968146854532779252769,309520135791156390482877474,19489294678055063681658478315364136320960026252206311575389301099468548936615991876664,127329198877328379256255779525488518864833873112022471120724970678525971362098938379213894,1393956766192807800893858451092503752318024,2371653598043580233245411324642615867866949542713412656992624933883336473676061777,187009080027397425040220702627048753069172624371366963745249763837152832502000783324617818,231612230420827952681989518865632045685172163076018108574633530896369876212831,51427510520914481405677022076661615232961031451169357450091616,51427510479007383278439303035111707295946236756359341852236897,87498573966248670007627848874618158523587681359752139366527347451763019320989916591064542677121866864,117296925749523303594671346296208813093126055566556,528232677023208435140113165495954116337145169277088221917939440898,1742413221485042697621715387905551719439620,3451264848478897975076894576182442108127672429587332883965779698425158,17039685887048791119097532441885587752400952649,8544974928193032787063435319217358623771448933732811817500991017777545602998389307393312524574057,696982703249649489134464017534816590241144,696982703249649489134168797521465664576890,37045314008291889782179,2357267558304572857436169510309,2238421686427551918456736685478,5397357526731373475494443725714463767805500850,380176407186797085380599830530711914345794020755840451,154865366211107688457472731382994607557,3451269787805790398988389506369520533004230429245973404549254436855241,421297581494705686296705933997199376240158536393674514679754825163,421297581494720654266884318968496173187764081776064882172369477069,231610794817161070708304602137943006150958122764068609551275501951201505091022,2297896001934901052658784935375,51427657670423073319274974403001399933585166271628706145803737,295012731672674566862413278,29856974723800044570495395249561066,1897365582024744430659357583453748675802835270835928333213647029638585891515506162,263883642161099218228120454721857396212,1897352915718938997626062540712288703382647964537002832057864274390699918266637817,2069121502376488532262019579972065099390458,10225576583397160986641800710836140108736759591221316722175]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 19259242779737995534935289753666937041964997930497334425509602975652865185044158667730469449663608638530815917879092972580958835505058985893903192440148321139102332424448795159691946881914054870805643522364411800275487883847496060199731295202599830360402411115072017935287752293248008960136098126127509507318530146515415510428151916127272929068918907222201270954934374089387588260375218150808339005659793028924711678525411818768103911140958586141063441474538172473329343330491341249489695608098515355046892552837824802519512635357889846234807761879079637762854411147780083941841047556797767683583944977028591353466083911037167142291627982402828226145009411844264132199660970888691664307399101188086620025310184078621809530620751545380084066336841678053824971213111424139853967481002947036540784441153870795190604595244422807660453148055903834399751047766878605707496427687308722002631014722025772057420053722490777750228428209175447312563345431470033599328020840414752586380658464738423430667176410056389172577581611981041912715379079596553824610271797322714304588846627808749644009320858499668741665642022317582125971537668565872486041763531766229242345052102451378156222602588864565087338841163805946058795612446563071227029695658058397193588820470491100924034108534352541131662884784877129268277994422215458589463706135556271070702933498377313561110093643553670906355362441442559761987468134400364109444963344300671485207677544623604469666705801148530587818188671485149480722661978827366778901308049226888996687622520266011511850519661240469617952003521722585004297751620900717668732548351693722042711155328495191274005230424160005867917656934317570259232996101648483414909391225594328190466164935574958414770899009624820311152241353337040400940767334795544059608443405116113211120644190240865469987172917573375551205768002470243170699450859605864098528933030549279211985150276846087160108106354378696682411251280506931969517423896394207926323083742555246781188463898382726481199821271824473227898957715036985017228681918596637757578665347107770236573940005327857571348507431875228592124899211671541277625501491450082999824549179303255939606090618011400157946520448851224426546619543944684601880836309422829984883954781946235360009394827370996584958164340234367229471583898409636771359878258048821944868832511852592092375238350600679746437009592446775265292222431360915239178746762674141906253226715675872828647264415763445155042248903938983363383168248880607724125331624946330885416199349294840619797638468333545325426961547815713426750962623945503134207528948631010937500820175062171704315848024705085517198136421495453731664466501277314528176680473640462759681739619206668249342057003620051951894309499944644220014111005877835460025620100442442573113767717573806903167059331947892681314159713426131531960076090931091355578000730887401017373451648918220499327954697132562191094928255213204644774744451274)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [304682365396367954632744744,1897365582024744430659357583453748675802835270835928333200340581481479948714614615,3451261558474904316887637194648736528659918906794826111240491578597243,1043087759789181159231990836078485890966453119856422714274251919243155717233243459106578079670,3773447981996061028642223955897,8544974928193032727748933963212658316630720271263379464612511491606695810589503264263122677899246,421296777829524127570734389146284786183617699788979015643836096496,70000434611756826782482857239995941547590713641349504117954896791525098958708299429198398198817726463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 654829726739610046269335769660450764205022439057338317112545052954606873651086707568406798555473640568111753105332184240231994889523205867019689279784086437876002001284073810299623872988042709958889527354679770569792688001280372991834667876776477893499700839819974187145594308293627067729057226531067314649935908892325166090251369061893390820473980259348123459248786816512189582216387123165022801393580138194219319231362306149524408270990370006353722053548512081116911344215468295605317361581915140159755500493501523082377950244921828529400631549518072498534646958304878845722995404346925006554887487003796894985877974087693262471226032560747430952303466595115596420722257671029902331344115750770426299902659681321057764967585149555038940564848493019120168285557428573000229946523542232386599088861599545017578584691386172294777489104482116288522900421816248442751154324744835265207804776889436389998332258300187152931415970608914306212819154967642889194063605710934192625822055786745105677844547604834535720807888151718767487244070937726938815040462121603889272887646347974038620182075974200358860183747707202976897795114431051180661794720400925599139312427053907462338729143835549124239956685491196800846867247729621710175607183003338987392702722458042661482074677622939992601081254818754882232324567500798007639985595906442399770561987329039530231357031696672291005416249450354216024800839593862852442647254400576801984210789704960813280106654697281439062064233573955114141867366213551884229066553195193592582624413675353261511742479426230093192139206851244066154901597688348754061804283522687108073944653718185845968472290202410409344174376242074289804390044097005415003919219441936773329864505263916536164775976616971421191612309191689596210685226433937418345263411769040207988290144131806234047365940174094632411339478159953179249959037588816052816902645339649417670283289803526874460858776237822717534001081984696903611456632437649735482250504567551003667951302759656009379144029748319317890748360041796862255461509798342386115714512701920719500547180621523177793846754697303644651509809549459725523701486594201681880376243338971977033034509023257588074500432179409962734539178062337742110301090531283321407612109951739486017507938410649701033238959676650874706757223022665808564519957405622520171921915596897529840743511531660277223864369922205822483137092992013511571142307895313973328026772269032405854971513085821648112143617372328358559880579798315310893284471969816157630597675213697563437533024779926288082229093938919551710572524962715021854895742132127204937650039275398837934047071089187658329693572051722290256917891027717510236829303307252930008746706566200274855862091723774174370326435471680230389046535018905977390505096995472070811829295682211267746083070629864733637870925274047445998862125063426329846289178384034808)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [231612009524504935383222361261443930151713289896963907861369483697500328009813,259945322155253498645160043,593522905270057345984512122461195089158307,421298786673733919854577093177271862715914908479417610606292148409,28272572909241845269530367239172897923640357522668128022283928589009592506,421294165647857081599174139314175339928142627325260157178969759933,36455018197933184131263,37192671561571062816960,1725645590887794898277172988718250458393822334516333473045919503163598,6277841126611947459144749720847054677828198678966616629456,2436495720228595419067758452950,1043073831945619401334580895227701964090059168217164492568204777696656237220166140022968721640,28272802101705035733219469354100083786326286407779016626698521239837122798,277154422952952319775224271699652518128,421298786673733919854577093177271862715914908479417610600386568512,2357267558304716977023365718351,375211802142050601562784648296052478053384262838243333408757326170,3451264850890187696029692429077483520238295120693638566044295588946281,16949807818608190974743135815056456709909684599,2139381646253007233267261907321,47811997908247223259213321121438996723144646232332534769721736,421296978868431117795627429425452606885537217103792960916155212178,28272761658492418145400492366560772360182269512074822441339236638239170967,10705653616839442038890063098594905224551768477,1043087759789181154705328602194725596123795414587102891772313287034822984003768089851947065831,28272761658492619821828637921980973737690972861567781796788615537885127148,2535588952401153201413209137645,8544917890190502513693006676121422259087275014301402142349812697004298588356467470836477054624242,69999967356440596592173110690786691146442956966208918107020243867739329811945878259719409233521189366,696982703574217583366856150860193460920823,573439185537640277273975831583785490749352921551759439460184153057916920589400558702567948558293030347263]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1647588252094079439342622514921774930095835988877017582519773600247702184670207711990104241466846313011414965341268518553873769987708408996726151400373745181981092605945713923123599849388786761661261674581459111949840060025687386486680633638610851568224638128906355184381982061827060913708609817166489161507476354138810943952223748028140896340893634911855889149266204316743385577220012715962770153618131319215730858465569116978684611463684708081400523143748708854207824189440282790448476550018641991699830251234390837671926640922229983393921532904460631130602760495927832303396640868931472617560945482317522577819972187768796990750211338773179569985984007501026874631136500469892779441735924099784747367740390779475894054403773759394005426766055188332185331655445685353307286093821228763821721452927807245275120593402420283380352372548396409428878366838859121095270213527108185393952500859828544620316314829401679570658348020841618420504706169771578681052789626408945129805303294754284207599102617989142605397386064707772075042687826062767052233220699375923668899914952782044940701007012652229772957046107646038065562330109039334631861007689466244306374552853238886176895910203258461638918657402184653393425215190961506761680050434545237415464071553500601364786173848382607812475607232577138192553351689342543458495746816179785724818300607910195970893053901334659350090085259344605699133562128825502452107332471012241983932866760052265425080649391946368306516493049076760446190942568231859556575727878678350405527520719683870593911411783796532637351013434354464706131456293868519999878148281471827676462458125464081759870656565104404155710318628746329186296642539187451097861144339707175413342708997332338738978218503734702725153071838860748700950430927393019990422864746652581503951045353177661203478756299663713055911014817661873810186660913609901678725485889116808753899967186525962310773583730416020162302602781215814413091093115193170102266550440402595245627425142239571354684308490848580046331799933703248018954321412721359570584516210231835286341886465527085751478014960350269566242064873383360768391203214609058015059929358439573025115853285065726679299702370357799660046231475072153641025383473408375240469442841140867924431280069812725211097200282946587739578084868407166836888208308612712532645593168226140961805203123942935920127109056493648523807881114504807235409703977287572314697686064907085854358237626392537719502083029372316128073427917247732826594872379405891866848127819644675887259139529241083838864287952237207075238676548916636533245225577050312368105701736962994462716674514897611946406997446720418758515192464907809650359722253178975795287091289445271408565964182395978160187261599911252772850370439051375195961492402201747774665888802755549704117596131641940489243245682725156095135923456869935072805758384688479614722390445704360267024622797194557142257839642917672278016626407334216394829128895476212455997440500830987462)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [24989077512599129068293971209986699,2476107384224474260751596364429,295010370201167567220515660,231612009524504935383222361261443930151713289896963907861369699887875970311070,691536856150918650112532729344156182193056,25962752060549764262578405214036898,276876482834883922386101159,51427510455060678906154634769670879972900854395919789991568362,231612009524524687865760475479143386784163330857545058221694221666376884691951,70000434607676786465309744571320917853928718640685991926940610462686760075117907830243149241852011519]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 34718516457909578205921069950419300464930016672071792615357011698292676848784989513453868327878113674068198183136430226260491762498413597687533483850613800730853815842404518705346351925019486747354132440526098344416296665424635744160027998402131357596641499773776415590117903339753199304158167544915285573189462266150793857938757401026864989235470145199403134045124541692362177501908379061527997129200122245545967083616430475454787774313698723962140287657321085124838239668690963842211856906743720302704637730697129099649601870960436409845800274302454861275570349697986447883630799174024187894767388389510684188068169034799344395259808837973802414564038335419544809636565925760320474177972791253950502789152965701976817655181407940629806843200046967062957945931157529243335199669666139600010292439593492785644708247726267538122365402517282246023318361752690146101302515096884353999482134041890116593482944553667607667760946279306526274143457613421565810305002402775458320374803622914614321617023030484215973917265470444624962335844759148281256118841563180594216544321495659798703439774797140985606753620749534595383545010916492253740057453862770013144271985688183102432609354174228238759259454563495373977129411763843202379038603961135276664926979448109274898714669778824562737302479400238731418586905568000162904360538055272136307326554830153988060303450890115372064717809953768681963956514045875037303547456760834445567770620192238941047722255386746810968879467468841475259444129020016988903704125540225792254334922783287714680967509435877205933436872207636250018468764276697143351055879632210645049218941853700241568349048902984378474485084114717341824074111282627626974313803347403139285024468614610706642308344493279791983682545576680940866839391670674968039147289422019161290205627585956453090493860742389975266750660882227978754456535767358859664058391981008641303148116120178261557110423421354738300742439640431341166940571299389850247338713078625744441899867450704622465301740402848283568930670496613136936029045105928025062597611600690251349027218360620214897066024277799351492902686936742773749750073514050657785750443175950367869874267772050842251876745806952025741677708960872489200496982903964401098909163245421822134156841336532937077885937007497468139788378675578979000230760828352443651768264862996336855234907464777042546382157712249679020602725065399325040971216955109374677650358205873671808886035930181187639692833699015810199687882088908991225212377437454429581894045191575949755698223846281525721612136503634231332432074026090691334212780949959748165967309514103894426647451213737343377785067496212914639876451274849262470541139932207526769228262488055742789361108287304588994604244305584836647957695279219462469755726767154350340475755893055338799761170962938858979980609821520456294920104347644038837501006175078543198027283180964340379435076347417205280856165977384)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28272950381409293870022260896172354754847813708125477033858579552917529623,4120019202840044132796371837976,5397395620408969733193057233077596967095444528,168822178809387606603971444087015482418,10142403264407387126731452154553395,295009779833293012843766836,51427510505948704862437806915983619997563694149586383170610229,85080734133492979066594167933251494974,264782796933714012697175104,2416720116099134423836301370433,85080734113695610434880810926969332804,2268172147088005049414071231560,259947093583189105867269194,461828554846816746537985100,30992789678531565876414268742542413,29856974740725743986936139279148110,304684728399065841694843985,2693894148418124077380078543956,2991065034675804242282220561493,3451254975452093492257337145758315096324665330881174957817050040804440,35421784130496021439578,301058541308287839143502940,691536856231969060364920366684918390989919,307098446706524521676907617,1881891329073827381334726354018,305895130084535885419652199,421294165647857081599174150209193175316385042475661713498988520552,2436487257009826217531498341482,421299992220591016236723022057457746763903729897596457923372295276,167500902667128020416826783050263831663,102820193392,4143813095423583345,85080734143402544010713867017989530742,461828407020607583086945399,3763492480676610735434146161784,3050424501049698372593137067130,4050661917871631396599383663740,3050424501049698372587767833725,18243686561005654557808087485114705637470839938,388084079850297963568538755,28042366043833304851591,37193104124854432081034,51428221658717320546470069548012014078809358636162088969872524,3763488853161210035830299436174,85080571794990405781694210867874374803,10323273131373531958878941419881065943535282471914682131610,421299188530856600493811356660640403689003717774973803311090017436,222466703393909317098972318,493260478438632557954409633,4129890079943263992403891168418,696982703330798934589699265315005591987363,257528946742000473762342054,3763492480676610709049088320680,51427510490980004691454059741036303351496193193670997221745835,10304702164983951444838244588397742,309522350535433719815775407,3723877189608053051911195862193,3451289534463104635785548172164962253550279691576663459419343580767411,2227012519653604516969650643044061765903540,30506011840789780536712617361974454,2386991415807583766335438628024,28272882986479139665386392355144173472412095707123834629883221850738566331,374183153098463745821511475211967241250153042697921727,301058836456188616423285952,549939509884731427354822205739844720665795,577178715886279451109385750502753301636293,19797493857452180447155474391049417,3763491271455481086042254517452,3050435381382074904257051632845,15173054942962997355906061826237647,2466267935355065087440246285521,309522350535497504375317714,421299992220591012581541659258758069867599520066133337927643997397,25962752060549764298615998326023383,4080405121582948001592711849176,305895129976429699126928601,28272896438472467915986041778464861885209239627700173788412787110649963739,421294165647857081599174139314175339908333168549780837553315161309,308303093296051953671120094,44214974365898902536844484252674918008472383726816,309522645521213711166448865,308303093242002159461770466,2436492093451136588377058223331,309521760131583148199027942,17039446328262478808116511819330506884757202151,4120019202840080170391631832296,3050406367162404153156858979561,3451282953449383292073454212265072029713697670107388646376211431728363,170161873994442462489674380258166645998,34536394557122156012783,36306507388855183975665,51428123614927877769018094417792660315116105749267034018325747,297428369414349415783277813,2436557382677474330519436207350,51428123614927877010618530437350792181234869578910934884590841,309521759627092029271745786,51428123608934257368655026127497272754616010993940288821961982,6277847120231232588947146744069347361781949409298262435071,2466271568626570575564973417728,3451291182378069038348045918832059246209476188478542565977913680110850,165508358440621090247257474014368933123,37488107906052837647628,25680714304861597836558,51428123576009549464119012657892405940118603595525877078074640,51428123549067132021528678895353288120987795563033505595565332,6277847112923233785898264479341809412398536047065468151065,2436525943521749829172438279450,421299188408244984602145978667794948006565539030166056304500974878,2139382855178772791505962837280,35049241881443712377145271124763937,4413800345921791270,231611678348548056110774485639898804103295989412178111810274276899606867911978,3451241810209891939011385439607513497093431417395505791556715013383468,74445774203715786664649797383481402670,257528356446190115056559409,1862080660929770536321371907379,3723878398533872664338930378037,213351479115658648808232851994165290297,6277862084546497198263446765201567032987158753682673640808,264782501767774641478083946,421299991999890702610540548359980743841586876413148903002437231980,17931749874120247487606912100476277,15543233676573343319999637532483848269934076525532206147912908040254755364182901040503,421297581298546254508244294798250849908474130414439466552176059776,696978712887878944851374525505055321367937,28272977366038529846370763605709049734697383881596706169237812104798840273,2436545286334863663240038786514,1897367390613571145698407035813600272400710274610992135087124426320805241525020117,28272977344646970601195086153865301630091402149606871355089421569814341083,127329684574196020226679120675106824275026317045394483627789841504065126433106211898828256,2089870091377103775827076163043,231612230542180632618692153371435678260505846998667946278976281653762896340453,231612230191647014452037467712993132650903723549167412694323819054517296997871,421294166113747699009371209534704507485216358877175466301496665586,231612230191647014452037467712993132650903723630297051108930500750306302141951]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 31637301623239981262765541600357537967310683790895736762301903129074220209480617955575057048304718385298383677751932162339838405726051234964288954040842281877143667657756700249255745599573264955325721071486777503552328264180520830385752557226541045295471999487506673615823294958023926386009537894853805675292217496014633121125961425796170733519471620447439077280032621648976573331835767515027307159859637471150079664770881891310228514788475357143158919784262452584644879621654785154822609352032262269435376634750601991219579367125457060941248834093047559408355869479247441916072448771873561896656912415420402875539948648471877814091934602489681705405064814342791428094272598933050352828156813024458373892793990927776647692278118927471687104172796991357874991678685963196984004246590913921558830522058079455129484537168942458249105184289287632500607157001371249368132130608387586802828160649396816776611113590436542526213033773430545347738503036320044721514629646466900631335780432385655676647336923224131888068579065891448642318597931866030907155506177499223541889209167028288538344956387493927999835039243549213189384807463096922396996642406386135956745684953248529209552970453064475619859484121812687691770033711480922400595161538823484365383160153237494137024299925668225469122652602212002674003711601293034983818646889574318280053202513180883983592638034909676274117996183894134167958013801407654982511743958725970873546082843377504749913497289696944501645119508219239211032360101926956807768610654395159899019029814122400884505608870918439449666790485558919629572133189637301723446931621518740215633618723156454288008149029026516666288048131271080360854924565119271665334055685253852583120616571237846542733122262396014869117311653941086150317736477440823336950921759995500235667442558691041554683596661404296818530548464652242210795757196767187242947316488436130056205996806172299462346908559021264516408687230374271497025332194826446451966443701715332452705609866053195694743808977512732358782430241756026696126786324267666881308990195641579642350813577620789006630521482575320065289456895355686231285887238917728578030403989826219980372824258722506095631027233410696661312955762300020009332466894527975344218111005681488565027942048961907687793462806192480001863456945683118822503862453897247571330506697276383266916073746740158712769984424756210354911841131852260934830260853170127323157831589365292777501322212069389241056262232471536007346741294682532332426320049774523439728235987857118946510788805562951705930838913950428878118357524731388385642294613862037077321570253080275423572966050625705607239183323307963806827854056633856361015366136381898598699272987277166683995494384608997293964350447447313566455766811035375649846014267402480071770970758737023466109254321303553027561509957155723871080055032366344620026180088934126946473623004292393361713285846463048596465742197704018185692428230897254846907960213324913577361543511672232474400201422155918910039172335254908089128432650785577309826039697409498671143092945764881492887776273009193736882652647778302358006109079107732618815367439264188253510762217450296865320419273135565781701915762188617475075888358133552944300254360175317829328860905848891404381318145788614278496878243946121904937866315611511940842961215455065436092484850119477432)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [13471011354342784740519850506596333034716735093,307094167260240339969451700,51428246148709669694368585831071172888687138655208870784706255,2525695103493445145635467241169,33832128924828120125821589575050962,81849667454010906777416687803055242044370350974681,1260165177169609706096111527340017896493736958324057820,2268149173217337386396398397151,34481304688683962324103680413312736,1822468997524277513190264514274,24339961177119318538453712347703011,3723878398533818590357076354789,2238421686427551925053806454504,308303831273901288814716651,2436492093451190638171267573484,362693684952237913229600494,1862084288150113378559626225392,247857539806734889492555506,2525624985795889471744608478963,37487243005998113793781,5709682301696517132684382637595283649372759803,3050406367162404153155515983613,308303831273912289031694079,6277865080990229157745834278703177820363048720370412988175,308303831273912289031169809,6277865077701850473751302712754796513023174791976879302441,6277772283673090381259052013449472368667538912375597344595,766340951154103595575713947576056282742056335636342619,37488324131611509565283,307103759657210868664346470,421295974385021926365056685133718207410059173269974569674591348583,3927605124642088808,51427731248171621870614676582793754697973063961434722131158890,35421856179289668888427,37340443892473248229228,309522349994931395518703469,3451278015931227928228014971150373746423652207030660942694770185512815,295004614078322860752021360,297430878387744801109092209,459410555597586292834477938,51428221658717319253005069296814395554919198893044595684714357,372357417537512892522473334,291385954105702490733389689,309522645611327484350408570,459410555597559907776636795,2129479336930903423118801151869,279289021235282238562314110,308311652477198167364380545,454574999820965605759788930,421296576962268593370072899737394595783681507177102796778257164163,1238086335987229865071686887300,6277847120231990988511127185937481243018119765397396170629,3723869935610413561351290267526,4129922732009214690340228736904,28272909938199289199483156369560191198200469588946459933402513237150705545,2990941722028486155076035454858,10304553583165017636569135665096587,10304702164991478743359784409114508,33832327020622881016240913838647181,20608176124192823071773857920722830,421295773370616881379069475800575573281819498398580927467898709903,10385831800987052239343518724794256,421297581175850821863811624190528260535106764469873414979295029139,19960248367116178744670220459288471,84415876746671973370733302711711672216,84416120006802767036113277992681088922,70456386216586847059251190246918006683,67131287827721168169719828957738575772,2080039781052617337283866620197561972008861,28272761638739132162787068443300174802277436656998687785366890275270829982,14317775398827192630992840816747663542198675359,299849172784728667197679520,3179183572322485750752964519841,305886274800611404637087650,211586961295173613380839331,2268132247370401051651385436069,19797493857452180447151076344539051,76337109623497718657709129788471994581515032386769010393491380,421299991901787042752297631911634684931667865080555560783559698358,1377589313209782669821853463667387065477047,2139417916241367092773257390009,28272909951363928210755594162363069255404814989945157969152758582754060218,3783299521305122785448399153083,372373504827760416759916477,421299992220591012581541670148458749903602531309451975830575425470,51428221706615113840520223406794280994092105872735836352980927,6277859094679522650368810625575146472161997704949895964609,2535607095586705494857717000130,504140810923327572298606533,307102579389785553017808845,37488324114002409990098,231608916922006851907738400175445598242938189965133170086565569548776954570709,307103760846235939496830934,461847149182795861154801624,696982703574088819461061451322748981094361,28272909918450220669010360567680356935952384306308594700942596995169036250,307104350925728376260306908,10304702164991035156725125017774045,309521759915322405422933982,25962752021863695295038106232694751,265991427046897935565858785,2476177510334213595615309440994,307102578525087812459997160,35421207768704862431213,3733781915305984529824146794478,1128466341894083539990772311960720954470786291322103807]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 93100998366370579555139590508388396815214738738701376667249468594391591737550682970514065193526396083467239685312942054250269395904771392451179155052072234667564740300382452291731729839028559421446058489517614063944449400611547787932519675972920236809870339576806884744148049313442626636025050081824916141151207395584332313618016561564364099138984578598374157853724035312957404862826448798305446300390077626347510404284145265747768524452583295069429181386046681293986611594803077755245175603839466528363782081396926712175196699973002707049873631488947180004397255314672985652613013847145580674614244416384652041368771151209473760885036911978632068299771155168875629403555948487504403202012419012039032097537320187070176019335430381855925632616917163205691153306677254067135532216213593573017630296225028956561124157792458260978649051861773883308747391096640675074742894288061611898041134966124007438261857122472755731633449043049734416730640266629588145828720644869622092983427042560482194526579567825938695359292580426627810016681041649593255663022331499645524956241064042185703732019935291516104489567217949257632184262332918638984833832042968700665259839857309854748074419922641581727303104609871829864383690669383826074641818389529601286292117067383143433919584830552688863121921280664471965679416931962400267309593621246294378222899329088191868349548312165576248753478580845411522709261376489624250781150574500791233897358098001114288912425345245735813250359610411871131095236036601831310515369273021354315454430708622246680349311179426685192827232182873624691323410044082702345319409067074960335777523725695749409396464795003108509457983075666535229841786372859964419991862056200132044182332313309326059697883969775809228325045437142627514210591824159988329429305396713761940648572608482663282986321937871387728018518213199864383906002453930314889277935445686583158805343382719032187485943079652233247373945953903447880970445182215233243106209404022025350762527489141113635570674152229166943140570980960114124321967817958333812019274190707485198944627781358970141188280112617806582871912878279192021481493428174063464010513431175131936998756887310086349326416307149074220904422891289112252182311933173934307238492366539780754018751614709656003200505461125373107553254238651777640078058606712731033389987742160074396408967997042630852827618471986010227900715084661524838653510416563381511745811775020641226242472490858411089522279289328851059739569915393687915192187093496866013384730817605622373182776648678513742777343845316012861890923616021795459765400721797012267439607508933351675008299672679430133030665984439160544697878858564825332112751268761168692218368181389639219680672110705546976279300844568663040404630345182625665023603235016921626347136385912204323340458179623574134476192333251801219847756385927957013142521863991331138380661319441287049716345822766923483833056576539203751209138540993043103492902958998356952962262243861727599898442557291151007030535283599776889553398261207467712861527539410095191518270165066796944831900418448152984706926670273802021769778636612292934320516289419831464962426644878633921975085784801625902705061302428732129774191201038528690117898799760091872322076539263071999284239910651424141066983762587881656159009942904716303118091664707327933)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [137752239000742619627779823237392694635347325790208,2505892903733876423708277286913,421296175105139918748051376047139563423384182357237214372154484739,28272842528458589348406701563532356110825129211106782583261209585515931654,3451241810009024683479011699793487204627622277698237484053911972521993,2525695110135119790055116449802,3783299521305050719057461848076,37783489987422799669263,51428221658717320546470069548012014078809654000248870420260881,36602663981590121457683,51427902869712170247648315106598334231684792991103785935218708,1743219071688496655301708261397,309522350535486500937541655,3763492480381246611295070234648,3763488851832612105955277449241,28337441763843861030939,1862080660929770534122348652572,10304702164988674333771660383987741,276871169560024181851695134,24502408684908899866776931010029600,309522645737445878182717474,28272909938199691007554007078691741889924212182811931297850436800172435491,631635859755516942799583328910709858904100,308303683645916503826180133,25962752096817538851017276697389094,4107678716832426024,51427755750134034982068582079915628342501824050617062016854057,696978715322273227605948756215245447374891,32322569069099636369452,23319278795876943833134,33059411971728812845105,3819448340680714291,37488252021223999973432,28558900518836120726630953609340985,3451241804987245212460434549288951626586403548513142523060984147781692,51427510455060678906149186928162248029920288865696405876287549,2079965362136947029619396683838,28272909928325256685492920558454599483911345792846696650404640336706447423,307103760629918017554524225,37487243104964090767432,270825949751560991858010186,290175847388020042164217932,2832519253416520878227651766350,309522645665377289028511823,421299188653489168470987001342777770727842949871871347502085482578,5709682301697571530745411503067556399972755546,85080734143406172115689785660422924381,85080896432393562271902303833058977888,2436487257009826210934428575841,17526131376891973987564163433015394,1822452069906255648387078727781,3793203037191682791815397779738,1355845140529606680952472286009100484782365,6277865080990229157745834278713087386634811586202727524648,6277847114385226039623535071254608030916817330665405458756,2505817944576991548189960874309,74445774203719413442108641271005522246,51427510455060678906149186927999919422403655964950139507157322,28272990841080372240368780167491658624570102862267554499367398648099285329,309521760167611957567564137,3763488853161210035821708487018,305895130102515090966096236,10385851581424967093944713275091314,6204104730964894379390676629898992596496889142030482385270,3773371812585605353525551180151,10385851615280202705440965206059388,1307904426916339778009562300521534632769938976884536122036270881938401861907485967292461066642,4278471909355921905637562001826,28272990826265808267945571023159892831965307731677099542414634902943541698,460616676341022876380801476,745364016324755793194757941752769267505137651428993479,279812878904908069673603906664735582691,5709671415985143756002345792452980166776695269,231612120100726190701571479088206309562723845196960267689253213855158882380276,206909537911220022927145000294878740875342437189013278020617112779948069314923080865655295]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12038526749822489368278577530005660847561150667559805990130033017934452284576344622367030715870232535996635346324663764573508822112988867325371827747468409173236926264552624221988620507374586797382723865160964875728885904276110565129581241499844966027664786569784522206497541402750355034939988739123408803171423321606491346165591414651529223094329257798682826590020359075558023090528575135964351400984458202336434287221414144966327104108957633441026063505675721142392022127844158717372702487007415664040031715841002144073091901301074559162981920743425234909092285924217398194844414255417699268313080068183324789713002090932236750720105443983384172267754430026166972463183529554442905214485015730391098549763706083416262091754242579840815134522361306218908434954689786194606319407375725867203272425479683379634548448315636211581980186803255747462647024217896263858168278462098457594136963184293756627037042537879091472904084856379074620809807242645151757891710358581007282416735692974288930879562637319315415186790561506455075039471466196743925671299490081328485664121015441826985456111035134708253692990029376509035482860568412848956296059028023461871144913472729461668080030109899819998757097729484551448587523668283142700542002248240958907567142378011579282305506241145547899112553659173797936005234809475319049752370694221650347983197844750283814223056223194211130364600232822572790940824614298657376782528269783752819484771918180541099130279869700748831119295641301605190840626843287577463458231309504828303736909302417821339443821353387333145467273622157314912503292651300926815725721963832010190661827254207217492164825874256103008273622107275579844947633052261178546957274713136760146367783127238443811973013621895633247874452217858767605805575127615473526392555671507124417046260386803258353423685084912499631340868613019565136578681640713038027344601170575225044684029173007103629633920385190579324860470923205539535602005544252011111846072809845817042558201880472618196001892845170458014194737450710163168219109654613050193220759357674357297592500187788249920468888082504882750307844001524157171398007611419896502759919523608867488357568604055586959457423243704458308932220515103316799896072010287347333262352634306298728313099759548376794768340317862585750617389608237317953020692471635433057246580375180604293255950620814921774606988156762233134886522062486908166592030039680040912402690747058917705776140707382149191389106944399248687267863230869975185179910197323545841022162431150594798819815391779891424843119631244890672323175229421233281504531958130925864025296477811819520654257429012060397356525161198822494532116468768387279074527965067149512714215377270865836139704125631661284913161170203957529979464488192739429202415994547452116268243276437020777630068639010322729697003777588763806960184278042731988489541314670593909218395471443729764472312464500586572538954308550329571081991349739188702050757850259754842569793260095886854808511897280439000700482244683076398036667541365055628308006348987619544478461612131583016221853142037325878927380087886298287898962952784)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [309522350535468915193948728,2386991415807799945715159050888,257528946796050270118652672,309522350427345129734843138,162184639830051325739460424228714720019,93546096568499122269984922109870003441665977985876,51428221706615113840520222077485115950634707039322916687096663,461828554846766162560101209,1747775317402283200554601264791981019769697,494463352555136346871114594,3486193907448908450652113349476,222465965398034580274719589,29856974723799454220641849069546343,3723878398533872686337485450090,3644650234838854561046080105324,3783299521305122741461758978927,2466271568626570575566047325040,2198811232685460106325825203058,295010370147117773816507252,1531978382552159711117198132890789352399065730272880790015537719486153199071290561218327227253,231608917191609609588359440534199791366323340314538312918633823078829390965624,421299992171521223721594143899777351181658510445210808799244757882,3451289534262163820468308951285013968538983915044963951883038414515067,231608916922003560697658407547306139097579461622131583577419565075089309444988,646734718537689035245809037931966748328115145635263423905611787133,671417286897507125878133575670327005902856192622787168102820260735,651671232209652653372273945479638799843063362235184209742636952448,640152700308404211077189161201737346308184211175749150699196689281,646734718537689035245809037931966748328115154638283470152591125378,673062791454828331920288544852884356407838919485400701719189531523,653316736766973859414428914662196150348046089097797743359006223236,1043073831945619401334580895227701562257327691551225643420515823825594211639471227468653996933,15543011306906035562374903190548741255065390394512373938187400017663942149450517130118,19489294665386769795830087470498051564148131116774767659448808402564690527982635395975,127328348626174243326975206936975288361497869873777542043684449086630603681589783427230601,209388625539827082382978301373002122423547105188331910280352504716287730680275481286355852,3031252380863288889958144851745971658797485982319537533119098137466154596037766029,231608916922003560697658407547306139097582120402641711903295377930882589535118,5513730387597953695091003759434828647693016496127052838458971421617039,3031252380863288889958144851745971658797485982319537939168267169215336027963730833,1043073831945619401334580895227701562257384565156691491506580069096068756600901741069402778516,231608916922003560697658407547306139097582121376316227216475848091987158969237,12549966909867292353472087104641346374853146462396901156528297119837591807718227471697032211803033,1897340247425053169235217674627531891487507079171593949713215269504792060080892827,56377825827973983316892,28272707718845797861507479109270000761686861386922511783818351856732089245,1862080660929770536320297511838,308303093241988962637884319,33102090922442304257551995165158304,2525699939344351599937371057062,28558900526089675608296524681817000,1897340247425053169235217674627531891487474406082762419046663041823281934814620585,25962752096824622490822376517249963,2436492093451136575180234337196,84415795567515961177601501204367518637,45168479335202436670185502797290116281901190660901423915286530478397664175,5709649635920062369688077963029934654043499440,1257883702847407272653900196785,6277847120231232588948476053234390819476146908980588227511,85080896283817785163665322033730825145,3451282953047354517905731695453739507068250709471359567669862994455483,2466273990020326920764349262780,1897340247425053169235217674627531891487507087147935519707438746017087468966456253,19960198792695831695346800077253566,2476177510334664072136748510143,2466271563903627561578576096192,31732093114755835898817,2386991416988733892787251751875,4040782583748739252703300103111,159656301898848418167440076558320038413501489796277808086598978764388221563840127943519183,5351970707595049856323001668912710863651193571562189272273456977882065,162184315222353895374032518914072783826,1822468996195931855299094817747,2129479336930903436314551299029,29856974723800339790458168908753878,37192960000856573127640,3451241804987245212460800147727519061971078087597215809413815295454170,9024387426292149115675112204876121785485342576423749037021,231608916922003560697658407547306139097567495243418536246025677192185568701407,5500250414264378375193670251891318832356197952940333624788241584925664,696981374102753636903678039636835883822049,212792345033652725940268002,1822452069758609631605758143459,37193103907133142903781,3763492480381408787072150285286,231608916922003560697658407547306139097582120889587919167291079245076315974637,10304702155319186526508251350576113,30830530399284500387288126004833266,231608916922006851907738400175445330584989165153909850506411111138609570687987,51428123584990842846941647786596062989082707401143317417077750,696981371100481597020858298937996871642103,28558900523671824005078462306888696,696981372966463282975253967034955984940025,5709671416650406791040807536913847425306733564,30992789678531565876379096182631421,28272653798956681870676778857252587504198874081784402203180682050352360447]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 364750798867296329854770590897986336230529237511303838425574090575488430414719145145709755676424220521267463890643622555039936093019498870334323804726987035286172316450089396491625762436153817937996490217031708602652946354066716164326516054295508801391909480669855520341577352781464113579995138244078710664867067995118895475772161580442062192528390623957246387709116535760989342692920007623374199622870389579401951035114768055019352739354927898245669197063797601764934891788915446597904517074994161278353372695639011607711533520668489843243084144765306366113770241162062054386183018101664979153670238959822559690361612522229551645786772561854331351719068966866242172632923775919096065786125104415035910167884657892509186664335079525550679342483718686874023051269381069641918467049337946491229572988178894228249453799236852256412406445058261765270684836942708436890061972874173033385057803042905179654992381010082305296258722749721445941565652621865284533578628207328392859320017763335286279776172112490268029914124375081317427506660705984178861489442892237030124472142537574157207898307230752612823922093576709676559960126829054586626927777363159451928206016324152814048774516120265316139946488869814408756723129518760375279416408643370009372560570442458716669055286779056531568618572252857014497736749678574034751559143305665124884906075039022143836348185464118726878097835450723900820672958933541667542411530747188412917600626834036692912336401245629569453755931699458266178514616909348427138395781698181681404257593812920916277871919016474878931260599749413419281984884727322433223760026887732288603291767762171663899247979356111364855557887566278816896405345844270858390973150743553451498952563952002625073376267431602580527692952109478180523242205438749656514784824879922836563568209318376412380318238160631599830856348835228233403944022938312005439791928882020793296234220235935402327640864940824107979518600566532003890364671280375546271935179381734219450903613027240209519596681918061245584805009488659429926507538223915338462965964527480907311496929144977517262776080506660014994926982177441239016686491895311288230833844348268555540370012887809980078665671316880567427474392965802755375677039031608604231057611323547413244936177469760613491285356523897625560932664625528081359119896610745931907015237449281422014912967139160225811970698769016542409674159832642146209658950603549968601397641171765649548979446069875271014701332417274725331023500998071993280409066901421150206493485123539753520158248829359457608277962834787401957642097912128060703705836902798244667332857592551632396601375703582214629194551142379963274869840609285424976295651048796852460798786877192271696736625396033936546840564909197500278280337536061462645010573075270001079049176392855418270085866786340659733067560907986115482456701652854790012628046963013483492320749284469965110700942775287082962754480425083256377666538201369957563010735866849102631693531911809448033671402907832827780782832123272803253325406134058835453101912893857575869150813992359660730696047036560109571810718755109123436110541030329372117616865679035021078338196472634931594988753048602019080768322550416785030684355653742515926907021737352199972616258451588860459695939782380)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [309521760167611957566516226,252573441568105699873661650736127028230,3783299521305122723869572934664,1043073831945619401334580895227701562257384567349657718368553551481517438794770485120919088171,3763492480381156550302202997804,127328348626174243326975206936975288361498236364387492168304609143314094215375338255363135,1043073831945619401334580895227701562257393551566177707248301160875358447444032665690107489356,35126762546024131374157,259946060457403796723379278,227304768179903626968476751,51427804804964427901620227018724926243125183855470340216368208,305890997725591199973977170,301054999191141112865401939,221258367852090647583960148,259946060457416992473525333,1257880076069948437562737536086,1257898213499882300444222696535,51427706710280381027718441870106268751943293894216465530661976,3451274722712230145069177436954633314309708155652683420808252851924057,3169280050826692272139925957722,3169263123504034425896656481371,421299188604413393299039513605192810921417322933515572225322167388,3451251684442954329916598981598216248071151621311572534567954348944477,10304672454427731124352693495114846,10304702149267915897954249730960479,10304702158946406058651975116926048,10142413171556249846133802480872545,85080896432375420562882314982115388515,71786750255154611560057517348058442852,165508440006055502898292060618570378341,83086648671663730686843616574586760295,680645826567266807663659115866879775747176,187012236975507697517784494359275486874779837353141148938382946087893095655599589227179113,148883677782597999560405806020672302190,189001529921146844086406023351862770235181661956325097947026108335610695438598248069213297,81853548186593037870064481060550849173017295072370,3763488853160777663870545046643,2268149173217337386396398955638,29856974740725743986920746115443832,309522645611318701143829627,37488252056408374029437,307103759981399656179084418,231612230420844415763282899980349930505654418430192498873045238696914569309315,110348280337824833009084591246181799307020939504774,1897340247425053169235217674627531891487430852599307334649317114364122555652189320,276871759891869938404863113,307103760846235939498667149,3723878398533872721526152506511,308310325320560923475487888,421300192842632297391325207017678547985256186331149349344352054417,2416686261896018120990121897106,166173459780896683451999504693614685331,421295371636105816631500590309387468255929682097182360769985424533,309521760131525973862296727,30911660040108546434440618560203928,2416686261896018120986900147353,4209285085732682627055917477018,276871612227832159625391259,37488107835667181907102,2238421686870327839213845851295,20284846164660239679188154043837600,2109692848188682590625582427298,299847253584602912997944492,268409131580566560356215982,766329623089144809635716481924055363414327971821300923,2139382855178826843498389613761,15254075620891415865506705872923843,51428123584989014542625512715566921288494148566750446123920582,6277772275269455966606360233778284581434427331282711522503,299849024472060377393966281,1822441189131085194763027262667,696981373615975810048128034555024592481485,36602664190497867607248,19797929666752245684287226529295571,2416739461273719729719708134613,8544860831298514135732886693705331198012567980413149213549868289858780018088326890871366246149349,5709682303027043301730011855023843929941486825,2268149173217211279009762258154,1306838495002627783661404677102453683694829,309522350517465499452091630,421294165647857081599174139314175339908330749665087906948810550511,307093872112330767941446899,252573441607618231214372233678394141940,1263279692931679371526087973231215791353077,5709671416650001182430174320750046927195122935,127328348626174243326975206936975337413337299915691415911217854152773605035391197977685241,309522350535479910310227197,307100218206544118195170559,305885979580635437106605314,37192959791947214531844,304677643984518454491655430,6277859087372014463712966725391678850886385106969116978439,309522350373271147880819977,32912919032622482009354,51427902869712170604509238943924919634995011296947744653356301,6277859085543710158467596376285987321299434998242945182993,3179184781838330948760569818386,28272572866455914539518847677666666331175435199451886048145887586938170643,766339489652466264672795743891223566495074279258238242,280497946928776286155484451,6277865071854416654956248739722219967390018378572349484325,421300393562723353568660706893161472432926390893424566062626024742,85080734143383199721626390246577941800,159656301898848418167440076558320038413501490108597134547080428731153014832222672223677742,256320610803686895212604720,93547479388928661569301018991217807951911171042615,421296175105139926421336412673866589179233342094651240747577552185,309522645521136743473458490,3179143669062061910571241385276,270825063190952745406737725,1747775317240073450998956097252609201286468,421299389520684837372330971861484559748341158706014735927340346695,309521759861241826231233866,19797890041791246993900453969014091,85080896313541645766305691673683799373,421298585929084018889074582614102073677389722200069262985481596238,231608916922003560697658407547306139097571485605099929501554794345874417921359,2466271569954772120498770586960,1822468994867730253194719407443,279289906697023172663291221,51427755750134034982068582079915628341292307935192074136497494,301050276248127122172587352,17039076246625870066642097822870873,301050276248127125394173274,37783526022810445786460,297422908529501675373440349,166173459780907564964967657078699666786,83086648750900355681845256570205646180,51428221706616209966748221583982933757716643085000578302389605,691536856232048340511687632346929394363752,46408252830416905764208795625849718115499338050938,84415795537810231953065727845861961083,903974209010588070967430214778590519933714138139241853,2505817945167323387346222493054,1043073831945619401334580895227701562257393552297062330369655085437826075618529094035617033615,2139382853407813291839349599632,421300394028676829067439478396364299373316484827536743025952075156,494463352555142944209481109,1852180768130978254737147374998,2505874764828491296101365165463,658865096222845454934085231954108244077977,127328348626174243326975206936975288361498236364365700137980730767476075474175917258124712,12683955004162955773931558578514606469805957167221802620751287899548190699009111436508442170437039,1897340247425053169235217674627532622416873274312600997381709634732754554966158778,6277865082451953976755952903819599677076958531046188953032,84415795567515961472821507958223416777,6277859087372014463712966725391678851772045004109273017807,12683466099612349233621775961276943382015815495044191597723715209790840381622860870959417507589589,33832327020622881016240913838124502,2282725274724190576058165138851393803035378432297460504770971815977417877303733720,1897340247425053169235217674627531891487496180830282745530098908672461449088675290,304684728399063645894782428,421299188604416386454392767294369373247121623572349010728587800030,168162595690993362888501136387050614239,1306809251581062428382219282824131415387621,2525623776427347999349089086951,28272572866455512780475879827552029824508328353051489585528310072622886381,37488324114002411826673,51427510455060678906149186927999919422403655964950139507027445,421300393317428275096793822624189857510225548739156966362036022774,18421804010340998236460517428456247619060215295]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2396113416258714955109388955854454849910271276726663063886061252289491672894653935687479419542261360100436654646460912910584859101172308394857443176067884975595000235374706638806528989096128823113408233176995096117537701402340497879044209874452122908127662658562283786902222471027841461061090986715936593769755097848357324759165738624129471063478972510112422533051754060472291763298616653859621735404254267218171641990439115105945553069454688869398494638577904029220701175204685610016850359084289334323774685447599069694794399481198405666837081281885855544866150324141885250856996243026185012916395267641645626263860143301882140077335402674633396534117227320774485106765657301534721967546891576912863765892679179039821157512968844198302573581008141166153629989342963481793051587030208304433051623769024313189883179799594544041494662210036296483083109732356331702267501788679917759171229323492033880698863238729853283905309678663975240237068667213287928226298012951389517231709264534498462618011289588758862498787063983589208541687300660318056094538717981365043011454384964814709074971647013027677615222719101787851230962877629341356800461317269074357684271330042373715307591211733783679235845571965365474661072689322259902881632252308260561684232826237430236948793746895264845593046601270696251193530316223030968318564095093873021693234066553934680488817747475230699889231446627435860086500018872772245623711867000823522887665350474717284298867027298344984491320503504941669229430943111302658554171906664966615440344654693108363881547226478276552597723589532490142142188813726475609019513779037905685585190119958585301855568727576948246995001214445088992423264508358213041824214828867777610880030841571321157281241221278473661954045462149453262961848684825360158322056453745508597376886627989472945195788391557585354491243957473627255859550470528806144496803218064850724736513803753748318616458422384284604065334660928914987791913646405968556852795344181258963684925544246495407679730041150518964709802034641155295415281934986265129105146481601242152838282027148730580225888525344380304351545372259200396904233414493249381323377661975825804902863760663581590857808892151650542344547332039014519302994163220914336683983889414779146875260888667783634559792380596313944057220051807691434060292774102901409549220395034405752694844165575389545853326678386717433888667942689221869576216695864836290541562952409465569249462242501797917386001356291969291035617792173339316854327265664295455421644706638581365838845422433093037342380203364489341264995682325658465489182484358501008421839549572132380658478667574119786295406662270535982378664696917334331924246748215831226220133569630195474881136007297109995320180481032842030826600916439843510610207691649865058811168244150746108170950344062020821199669651741200989637377883904467836629610356852517407333863410017082556307033348972996741022852553563613937373671020756458742673324189874927174773467832155638443038136761603891600481374840115413973461879885759899712282781571168477018569775343369816240949334627049045597864822020333866659880834931933509310233624798558779500042388966250791113293228864942304483670803707135016165805101899827716358576235802359449709697868422824475487017087096916620212215772542245809317675301943017383693588854667229813501353554031737424037553163818593098264190409187729452844280762025431634898290137288369648517801120323237967582519863446732381132532340088262767599492821109615195510389857727285198990671603322976954880699563619011390797685139062392510)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [308303831273912289031171600,15543011306906035562374903190548741255065702681199644958392007054035497876727836651044,301050276302176920407781069,3793161928547610526921207000786,93546096568499122269984922109870003441665977855791,2109677131710467892056150552368,3486193911581033170746695659318,56375537992777484185407,24989077562166415892116873770610496,20608195903425058517593001971986325,6277823167679471103307777922491529426956185909051906240417,150543054743524128720993445034840717379498910592997,6277772272346274280535789419921859118647663293169694846962,1812559432138174599471273848819,1043073831945619401334580895237577000131073631309815403880673088733370365743255316851129233406,51427633150486381027636511938421455641891406575040578008297471]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1449660341175787618544406919117236361575155381155435000908707498416486458987375666467490815388859339379877621231325009536929188442804748076974760527631610127688815601747790923453234243566262595345678391383977306490618195288192086832674403664534828948338996139136450302263267017546687409612772047077582835561770987501160400333408228753515797351497064409411032455594959147672785164671252340522805949885205475167602406725169772237189332971692803031198041208858563087059862233450831470512241301336820243894514648548671528671573905299924831035406956540134565327313061714828836138136673493835249598054066680632623492505157996774654576341503368895761931449990033302654296914019443385754804708856722899571902404271645338500149308331607188015340230662188944485740881948302583329488373503901430101883835143958673391738640337145270619760630920728294357872864263849144892224153525658695882225576512884186001906433693990687033349812358740288607411451059217704151486860788950491214673693864535050971906012216918690855911273148862158010444212280621367068993242661726162777138035839725365026322365192694633416220895985052273337108457747002532351842168628222649942078097403372962124220834490993828279417587700908102230035610221335537414019046699685240896015298046013884738811256545740584280202642732644666351212526717367704565031580791422660941066213277331862092528444556750077630471598825153151051266164016159954639904005721793329423959399017112226145570842617196965472323489766072131844123764587993004514043254343518722789562955330368591415614695477795838821151915458937537337264829559384786296645550455250788635524833166991601740157775371428904073324005834100374775376934666003578655461091472111888589390943186996449046284487285338964682007154983721429150207748952923099482837361170324456719856171321222417876919417041903689427927582022553301180648347287126237880401353004455392519185339810019764265104861640553988032423598187802893239978527482131191008051744372357474377775086764277327586777430610467024613578436291627484922233228272205553255894800994091413470281908926877025600890199546568058723860174768295299592322809732950283125453998161154261708601136497604794821748037296589366042998525804660227582090797357340319410949576446640871359581914065832473115614343817869017875196328443173549106243345217683227440335691689646119254607917573650805320871426012775915367504409988154508269633780394111256481650340236448468885367387357253821004987039055060178923035888530762879270124595551513922252488282287942187726699575424041240182411285941193099682563671874915259875079247354071278021277473745093712925858915327593476922883031811464761025159685096452330409610880334705123149649826359195012571133245030212757137000964285436407238434477304017099351739602442844504578462344021840646445627785891118083120421203222153164639722800806911000294228268546125610614482814954176189720865503980445034970284706800414399008414)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [309522350517454505678581795,34535439787401395220516,275661653156333624854229029,290170534095339424681734182,30107680711777067642919,166172485690399667443894345171471872041,78947109196495243560279423575679534708021868363679617175924782,82160985285013224111363347760361859913066274351245202846527535,79750578218624738698050404621850116009282969860571013593575472,15543011306906035562374903190548741255065657943576360112754449351395337363475315372081,28272572866455512780475879827552018932811859053567437368655063868349526071,11151728446399926490721623331694037678528311357,653316736766973859414428914662196150348046090278587557650568491070,34978161645170424459328,1263279692931679371525645197321452721188929,15253956775020424180203468629651522,1306838495002627783660961901197088123170883,28272572866455512780475879827552018932808532134206364287844931297874161733,72519357019459282458111575206314884297933056388548445834719308,93546096568499122269984922109870003441675105906897,421300192450172742723009379878928314864900233463422308209258836193,421295371636102823476147336620876006844623000648385312561101713634,6277862078699063401267072177426237108321486445911597297894,2466273990020272877568820818151,28272572866455512780475879827552018932810804358375409714090331447202427114,3451241804987245212460434549261721061134032333226086643530624143601899,28272572866455512780475879827552018932810317431960677170832192667088204012,28272572866455512780475879827552018932810317431960679089599847499580387565,81960118029480850326920602498819214587751000003957432488734958,78746241940962869775836678314136889382706594016391846818132207,78143640174365748422508442529508953406760767893723299504894192,80554047240754233835821385668020697310544072384397488757846258,81960118029480850326920602498819214587751000076023823693426931,79549710963092364913607659360307470683967695585349634440474868,78143640174365748422508442529508953406760767965789690709586165,78947109196495243560279423575679534708021869462681087127236854,15543011306906035562374903190548741255064721279609585455345879938734833869770742903032,231608916922003560697658407547306139097592091478463019621462669001774790521082,3120133661327169573053394278481634295337604063575445268755443464462203690076942587,3451241804987245212460434549261721061134071952143637349968296320053500,3451241804987245212460434549261721061134071952139062359268637630968061,15543011306906035562374903190548741255065568762372307190253442543833303616011947356415,81960118029480850326920602498819214587751000454389962993217793,3451241804987245212460434549261721061134071966652813959362814248661250,2816342263238830031251997103569846901821816890781001716062812364914056996625461508,22828256823899741636472912622850974684939767871392977088921334136549568956337066488070,28272572866455512780475879827552018932812021362358241523963165687313510664,15543011306906035562374903190548741255065568795050050591953896753214523499494031765770,671417286897507125878133575670327005902856194836666723505827918091,2786699488394077085223562931407622797411379774706678821718438656123450364779081997,28272572866455512780475879827552018932810885497917344192405300056398672143,3451241804987245212460434549261721061133913478889367702082991379591441,15543011306906035562374903190548741255065658068817552969517375170122907082364216193299,15543011306906035562374903190548741255065702681199644958392004635593418726324241936661,1230497058054655770349468171006201384563448402529200392300920045357073691814346625559317491990,150207160407062471966487813843530442451592822440517244294186404739707626454412457497014551,2379064290208345922342539974426031685076676161715345599458817399486172371998617881,1897340247425053169235217674627531891487512534325803818374583155150209777574850843,189005658092542823760681727208414770212858277070847192715872643881261533957828703482163485,188998372847025830054607629198982467979428403005662435259278345232165419397424318112739615,28272572866455512780475879827552018932811858964401900780289767917801681185,3451289536270983510330843750192390119582107029280481782723749013270820,2416734624242149630103517409574,20609216102643610803790118681293096,2525685431496448285460685861162,34156746505225290970786595963875627,167497575985481663631983977054207979823,15543011306906035562374903190548747242839025868614674793849835710089945221973620994352,30830530399284500837718460707811633,252573928623278292400632431446867751219,287758586387105632583102772,37488324114019323523382,28272572866455512780475879827552018932809992972843862716999638532653592890,3451241809004688405817142732951041927431871625495950203034387004502356,84415795537810231953065727845861863766,30586943388243852857990029369291096,10304583307029900516083011270193498,2379064290208345922342539974426031685076676161715345738141951722397972777591943634,25962752060549764190501019967271379,51427510514925247517483573152885465732691759232983348681290201,51427510514925247517483573152885465735110201690447119581098461,25962603507745049944881226211930590,51427927389637534964895380020619076545585125028175781769425386,1257883702847407281449993220588,51427510514925247517483573152885465732691759232901977304642045,168829156671377370094355553307044327935]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1239813614657019782130623577571154128037461369434968614149803422587126806469315030578328560213112060003168967397373611848019536695712984098069398689146704320251398970445179269209202694769542598862894839552349060910646004846771241712775616975389360505957120725815030399163281078438824573160627488817352739834871514889130136680824540050164802783535263101344607396608920081944357462131414852300917869297050698531607926273908372216316991408353905565800791998832846530596760661271677087006778457841489033955891766602035241275727184238841218994897162882736418068331451767483575761919649344126677128547128653507972946319252849405808645032517964444966968571775088366166330942479243658763705854126745016155087625629659670345137881167775912364028799334641204240967994681823818957775051885870259057963423641165387471951503332227865690770447302175643225665004890126344562444447277997399009330460896862765931774541410660451658366664151585471267583407244329750525486731717043896842881684992885655435767798478768376676643343134842533374064215850957998503782628063930681225448613670108426145334630817961510932957006230376874132169743870396548719946636880360903380536709218705029636070661016504778269089145289239006841278455262620200356022455484160827043432460686852358174235210528054872500940241497714726336140105088509820797287244104216390456353254399308019537724640420139601015358857953930603272730128781290111424887590075490170560611380119330970980296521764346293723957448309740793674707561379511154066635826147170285078487826742474200358587004741282080867254994470447833513246655539772143011907053786648695375275255823260548225522530847534119371916177693042255120850065254555440583898825167627175008601973193307995881848117474670489462266255098177873717826187501521459377018913791175740518729024318229535489393964478002362197113419597973785169019395917575843002821491757927912579866881709478756174298992324693053757187916272628652953433061918247808919558754897934916936054047920980636775029326875856269990921293074304816090005025715243125366729673031624300296645268634177189029852169204824664571335516503492939458233370048051236835292030833342896414910533017693425038527604872540856391125728153115766298437748318900110106925253408690694267941416649478452500487599720434397998961707654805820623278054145864157015223053590199682453815792181094222794465576667280080458592874422103788952943828235572663091180489493287881438752223704717612707617495456824938731962457909150715206561883047124943745987063474021862147887906951493922353049296861682318051508770680206992770884927820009795571176664477252535725108390880084685733183507163009865297972647057909276270835371182034912985459504052872207745901696548282726605221313148683681257460718592920942136018787772201587870381519853025361204524905744131792493852853024868955626659868028862161200335316705618144752631397624466882970168144697723774240207826812760923243496133279384538124520583351553097239031993712410869345419145862303540284310117581101405083858676006981517588452475792768317711039617576683768181524236641674783463996193217412355375106872271199696006809786966210040396354616754479434879829961763693177053401767432101523492562563916313166788999273300738763854880869891324)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277772279653960878599068988389339078697724515735104303652,3451241804987245212460434549261722390687051798491754022941318580548250,3050356800613450082207563690652,51428246235517753123363032454537726149667506386504446614352545,6277772282211588743928149095245787537131991637421781856931,6277862078699063401267072177396515665275301285787151544997,290413121363323476848454586721927695932211445521892786665932265717700156502694,166172485670591416561270988852358984359,309522350427393520863949480,421300193161397351450829006137690826406246490735920697188524929708,51428246148702727383179855277232256329935267754861593370210990,73724560552653525164768046775570756249824709732887010412507823,6277847119135106360948969555416583738130397041677678588610,1897367392491115779472117805673160834880525202333747168924123907390421329438487238,3783299521305050683868794794695,24339891873029890508270741239018185,297431321127621364546646731,24339961177118580614623372737950412,309521760167592153471824590,37192095100820371059408,34015257279937146369996703331096925388236597081364465306035655470239625938,51427657670423073676108676315912876234418352538831326121734867,51427657670423073676108676315912876234418352538831322363638484,51427657670423073676108676315912876234418352646926514882261717,51427657670423073676108676315912876234418352538831312431526616,421298987393854910875072677448905300989212277751741493543282586329,37488107835667181777632,51427927410595835246899332035770855062493351615046459281814242,276871021986071593517462243,301058836402119036642308836,280504588657459513487667941,3644649025913052998198540940006,3486192698523052831414101717735,34156647478486546852598143961936616,231608916922003560697658407547306228322372225868237426435392495325133441250025,51428123608937547174608492101363438973139004696220170643223274,1897340247425053169235217674627531891487507088478704731005207412434814478844900075,1897340247425053169235217674627531891487496197449121623866046492967714859579781870,85080734054259980406329507454762234607,85080734004695224972493117330371523312,15543011306906035562374903190548741255065702681191667968141445543498813202061212005107,28272572866455512780475879827552018932810317461688163075155924073113072372,301058836456188620181385973,309521759627092029003313911,2268149173217211279009762816760,696982703006230871793214337769265763070713,51427510455060678906149186927999919424822098026121355809174308,30505942512520507894598563736072997,121639047841911049083815996694191878955,421299991582917210349224931685825101259026839432038726612660171617,3451241804987245212460800147727514409105116038383109463657385280582511,766340951154103595575713947579684388582655114897437580,51427927416580318630345142789472930700543100396918242140402573,421297581175916672743129460507264437423847301059789291297485271950,3451259911965226011458768111280342277260260962344529005536017716261785,231608916922003560697658407547306139097596078594909375616852429508046423569306,3451241809406741687927377373576350578451282207736156285594085298189212,3451241810411298644947130983785680488136418478834974255141925258965918,301058541290275639657804704,10080231899583740070702843256882801742343769304536820238482974896856576721178017358311102878823339,421294165647857081599174139314175339908330749664871569239953388540,3451292822056936435844286349570672620304058468633074922178249944904703]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 252293275041414146711865312375655748627521642552504700948754483427354223851283632132998397400580654686654868517462034853934776654559847953606545106537591861857390132160277239221088911540364254470653696823588264305059720960134983839400560976237498764050583953890055898903386542360602371573418118389084074766172140819192045133705564110067561294102721411857556286586885568323617054256973825937746631134159392075347008706971100010852551809989537632927077180580537429155588737829762699458249367962546697745884272150759756015316419170112630571263402456200011133806910314077934386924337626619804670063669962926891720270576124309651619659883580903989140413517210430577137442681300243597301266983066308168978864225334743592834872278661430378158209804969840333483714843588658537403427065756108449810752803754620102772285231602034266903309382839388775357846597396694048236074610265862727731676928236490043049038711024592813479157489973318363761325160840099638213296120792288450071136147043065527413630212778627528265556264228392064281680891889332224771849877287579575708802669585226647448579559072718031249518601334179303752391691207695282899873371932822108312346052388195902921027702687573785549764258200879577549377772699308703627572186127062743699614567426922608153169955211706940645774940600438727030226317903731711390212654446998145809854202817655983663792083880243504734863975727324821516953647935228981113122002253206377000152213743553302288930622360748847707759653039038649081673073470980675377997836311411570594111165789612163301504073170463667281439603151837421683588977949343435068316821640740792921787869559366837567324270810695639754007446239264281579524577993689036027875558164292625257372924656793692299243713440770559798470968323178228041483712950794906715216189672538730397583397288100030843219136390489232859184967545365067640102505786090707825636854875385618954653337688966247873113655976757319359247217029439058686543399904621144053242995356404247009417154020503402706873678081874375952433306846155368415590975668584281168236533517125733709088629637502366046586886135141403432235170354994723792396515292165663271545242846345127988924598720084442398615662850299537977567447138637427098990143652521219578137586938194586070698129745985239564427963697022569916695128751581847193463061649279249886749929176738185146411872434154643876504151348816491993483408495347888429263404892719302760394011869801906707074112606629064570342297706153440594640326531254253734876003964378258533421947841163081654837314893372907015522812773323231927110137503358354927755586199179680452141827106066484342785427348665316267102344069764790151933121534412434571358341960012594222925717143673640040009786370524466229596677638242149800676488497767142592377410048243424697312542803326039714952503276043366842381716836409154021413439903522905840282827419105019981489596148861785879073282563306636059950498262740228815765684322575887470057224091566143050916911739703446566856901093086810174145977335246125775862919407629463393755511877865798153459115217592443669272127673343497661011483103929120702677015518922142245753740)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [28272572866455512780475879827552018932810804417800158377247428529884509296,51427510455060678906149186927999919422403655964950139508110578,696981371100481597020858298937996603208948,277154422952948685914143639314405405941,18600585601120942587113599606697196462533653760,1257883702847082989287178286346,305895129976396709213680907,231608916922003560697658407547306139097596078594909378036032486520994334684428,309521760131561158234912013,3644649027093734699704593593616,51427657670423073676108676315912876234418352538831298741155095,37192960009647294952731,51428123617913723785249795569771009500759758700946628891915551,421298987810693689951800196491731753328473166249719083488016512291,6277841126611947459144749720847054677828198678942725715238,51428246235515924819046897383508584449078947678381711690216743,2446396823281625134151064532264,6277862078699063401267072177396515665275301239587798955305,421300192450172742723009374431086643854829713447826199278821750060,421299991999890702610540548359980743841586876413148902975056655665,1677075682668208464557948565369922405446968,51427755750139150773038903741285802671324566602341666472080697,6277772272346274280535789663399920552996963554324573861179,110354525014776092593427474556013909635699277804861,29856974723799011426673701659522367,51428221688655085594770088841409583962592188717439289098777922,51428221658717320546470069548012014078809358636162083869439301,421299188530856600493811356660640403689003717774973803287199102278,6277859094679522650367481316410103014467836242865782437194,421299991901787042752297631911634684931667865080555556356521997643,421296175105148907714986844251377660313980734817602528911606166860,84416120086082913803342902408424961358,231608916922003560697658407547306228322372225949386876729872796425989765117263,231608916922003560697658407547306139097592091478463017202873123969775118038353,5709682305021128614982271691762444252172268882,85080896392775852466333774888106898774,5709682303027043301730011855113918122049320279,2367094903008582612568322848088,28272963881132700508252043669858711511153364884434124713278447108301960538,51428000949416188840962518606727677232630433967149667671356764,2971186667128732985179490137438,6277832147145530864375307365960863078845243892391373714783,421299992220591014409845975393829099009297689002242678926418916706,421299188236590514229270655425794650172910604723877875712242496871,421299188261110444345563167567505828488981146239416838513359074665,78202758271823974810452687506148669142573819182875544835681047808326271355000536323027565717337224557,10714353050872760251413865325901887526366447263497383611596022819764549539214104249810389958636923,102811064724760843974596956720883533393714360686737360339125068560508668288194121237732391819754780036,65288135820293826218172745790779652586583144015527348027176325,51427927389630227278297316741050678404776008745783749227492742,54039569510480894289379011144391514368927721960046328228754824,231611126074025770993336764391222197135304011786519970287708467399431187346825,6277784256659878805348483667586543188637070587310495937930,421299188334685198641564568034066059627614530481278174248305964428,28272909954657347928665736906875470067414692492686626072546892947781858702,51428123567030083538162416319632705177124070358649972678997391,28272572866455512780475879827552018932811940232739172091830755774883607952,421299992196062104462475126553775659178994563651027454952866067858,307104349664727064778847636,28272977346294082562534982792390513834428366574798144072992068080378492310,51428123576009549464119012657892405940118603595525853187159450,304684727750620068489147803,37192095212952838649245,37488252056425285596592,37488252021240913507764,168167464004140318298998057034499405239,24503517949301797123170526361597372,51427927416580318630345142789472930700543100396918213686080957,37488324131624394470846,6277772279288585469266343258838417870518653771805768299969,231612230528694074856480404437947406676249221646670084824210674575738594932172,421299188677973179260602178806393549403799061438280109230392620493,3451282952243811935990274995017557925260101419254649335924903592080852,51428123549067131174078582614849281873267088730529214156256727,3451282949029617055475085453260514263103517038468069577818578424706528,421299188604416386454392767294369373247121623572204886715427730913,28272734691963934441981850260138873905119967628621250216531127663452239332,421294166162787556317079653002171287766138280129342221676625278437,51427510517918402870737262329366612276139926773601322065475046,189001529921146844086406023351862770235181661956330542467006590333144817732114523613640173,290170532924155007509902830,3050424504739119251528302048752,2832481768008691151386056275442,766340951867901669159094569426866082367115713100297715,51428270755453714485771420702681178978778025701428659471267318,766335470522963604689770683757933596680732625889310199,10705381388952063383585697318710047451885057535]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 27390210971369720271476839391606286985403519028010134427993869050198865609831434842490934143084674063128331107625818468625787660013611564359732993987409960925678123427844542758552039180196452504403271484403154857315879275687364286548856117075718144245536804648141188879971473094697742299989725429505565570279055288416229691847185431348112816206600144100141936677586240372504712736975754084537907855634823300080202601975294075225924107268733832128320893172869174605128690062352830550146381834064852941586361566989610518343038983938895076094193570422490881017949347107488905807583386964376826967505021082827727879287575456074505898365679108135515612416074687531199632500385008559532293985438300801070443455451401482427147311031744554355490669270705329114938292285823199834935928281098439182909057251477285120420698642366914518048262983037228864425645887234453524094650687569126544963535341442251487016937981000026998855757026158895553245814660736044077697992724173278826082283417315093890055522929044281440934433638803469468531683239674907833418899039671072174724084928168370422993082726155853345287276559979493503508606398876767115875559866977058194839474947817325724498868027092492330587548899329710359142838718585060037549051847960836620660602920129555431748272369159466578186237661271776983968052234414845289677609534102791287839995986788779027548086487197140423613263246053829560998328578020182829133190491584480558543231240110972935928379989735979240254400109155077402462196250231449213646032975917170735876501382011339662877025279462258558072921178875129910630114222876577940886059019520238826245710366371669351760225412389986895716077976882022498280253275622727723520348453839280520076473132085720621949582869635098558796485533550282850310206968246795339148411456739582084392354663260669451936335970408801324650640781734397902740080971259032881866739276292244101377956330752620795060115727814858773250570349904685631091559333592701122760240965324315243854860243055914037294475369092020248933233596316443943315454239923458540257661265525339199703764052911537226812350251802552845839544191522226589985039622179896673117139992333579391627967831889901910851113437868527519128830869461542141900281724677893849933447601251547078271780390080553362105812120166362894683262395220624129574372306827389757846304455823369821223850695474493463708018284808272590094839321307771031084128463668419785057955249147185050630865846732820415540033783059184108116957047885835640692874152427205500540292261932243255487224509077994798644240564908257571075483672604814483278579285973080732890541271462285763814351173185305848435139287167994066602739581396536596803184237772739403340278319833326001860614876749314802730386562922584672620763176599772391603751065630491406220019701869050481778969397304235269188704570088614695580710518983570882939283964319843345178637237676169805907651506866635894925431252181645003033371623101694266412777276731960095878560732407900392765587337028702872414115530589930679635767503768810974991252348502422201039705288432540406431970647686817123669848699214585884402398021801183142358992793405522188567773492023368554304318504283513953643741794106468278481135943949355661792333047982939123381461566586827344264789774124694177629031149316)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [15254224201504523285520718379136514,315249721800857476676760618423394995566607684330112693533634283172394052240401562596350598418566215949512076325533284,11151712112846476792593413095096084874974017226,231611126020100940140242516004096885279571947279166092310895555025717146433230,6277772272346274280535789419921865163867633791357668308709,51427633150486381027636511938421455641892439664830062328559337,37635519740046482913002,696981371668389068341547059902327607146240,9220040985592711020607543015008052318542318622874093139754,301058541308287835116975965,421299188310168263142082345422037300594650051474534209206632068963,6277820174524117849618601441344992024008561633901721958245,301058836402145420894844774,51428246148702727383179855277232256329935267754855000863848296,51427510455060678906149186927999968940005227380161135473080169,28272909931617270921062684421944081063271946856011351368769206179094345584,421299188113957938578051748780845317105803991323289475226864465777,309521760167592166357219186,1383061744543870982590090317456573585733495,168832158646351549402378044541425923960,231612230569120829815823038532049266012534454210373991637889080628161727969263,19960040336370803166665012697937904,249136132178966270885703624139535481019771122920594283155204638998796746598577879185348659330549661707628907949096154962202408952,5053081079923297456106290157243196158732379176333818515463298190831691230866899009887419122213069289037660201793842589686880145372084675427142946272370067912703]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2109776057461985658071211461190730775760166157671728111573657834895573735184314753743796746637269365970555884590787908046281008632312588912296682057987843318417568562727924425685446493315893547601204891384111623479463545565908010043172408140085552576783806343091571276485876180821458730183621069033759670243267664092398619674139205140902100522068648484728877666908362139637465106609362818566569545656804182982126196463078914334126044691657131834071378748721829522260257284044216161448142157218389357606251653581322047763570201437752827496949529048530877600683807473315674919752259427850541159482258987867909265939554913785224934144249087558197495120368741912906752787678038751891634356393123452850114474806137268915830330511198621438685432050564052321506385309373946186330685615728924708372139003919485821860731448346706864994796434028005569695206645931459779792132138352334495945031230832051003342405383204605473791762007843666091424012154071745269820021785497870088903082242499835822491795698230959382621812375773596246186593208823021820066939006822071013898769798372260511302831145367126894944498134469726942629157779774143117023173606612898132698030752451460211698290510732388965430949476247212697024935325471179472172321126466146950857262125506088853336527146528598181792306036841158194535630934400832621900471414616247506963484949129256068946987031150999378410117763215428913024650664554357332755759339623541863651628467611012183602570889768535542968857184287577582772009085336255655943148346413594067586236310407591159375091710825963956302713045158583538537422996628223161214545213513253013678542051244841762915333678868495524062207173458613499527323260007921379035418193742403510904134124545733270849322889752396060533778389357420058066088173710799433970698806617555515653589886058178088077756803469327457158470897639299533120503527152870103536468614414230515123782674262538507932275685434366889063692808200043050547335302266514691719701810353130211009458051326942807917601491881746894242989189767051626395068056424792744926061449869806684006187499527213920027762890445165750247308236322846541864305996468815624053451594062943750914996662858609109835067716048989147945934838726440913022657891806230203370070912652526810565558072689372007537616655246939126283039386219577206713036089520310952058714752152027809833832517125630081502621347439291562785008303942492332690704578159793405572687455680859791785331360337596518353888359411044065865562104114220637916463674650784436684631413324293836868129142830126265439491227319450832417520877026448354125395133120775646839663894477196222649579916968447712453604938558476749925030825408919772901248452253126953207510429425358877199313947027807168789276044421354911445130379516330519442225854786446164591950279662599552292581629319096988063712333393375508100331383749450325872802691779639033029814369998414457105937848607063868316800030347197)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3451291176551815108386892795339461786458765012562968784923826775668850,3451291176551815108386892795339461786458765012562968784897437153900915,2416734624242149627904492616053,5621570174266556254269671819782907170387565106468837780758405506316687,51428123549059458112071186609470143740830164571533279354960272,2109703728963943103045894257041,51427731245178465402301948743359945047522508799877460557838738,421300192450172742723009374431086643854829713446763237614697068948,3451261558474904316887637194648736528659918905585900291546673944213909,1383032501771352640569909354290067425671576,1742414546169283596416676143470514222938522,51428074509210189777697524948100462798444971924729955458922909,421294166040187913047808544333503525574307714327464518698273257889,51428221703620862361038534723815316649606926838716038338853282,28272572866455512780475879827552018932807883097099047434283267598317664675,3763492480381408793662777604517,51427755750140247300680315492025671982592032722276915529136550,421299188530829659537022953561500197589463264946655690260781218215,4449958886924630441,2387028893689268060276178303403,10385851615280202795499763614628269,766338758901647599221336642052435314158125630998624689,3451291181574379321890869037633839672622283026271395634573835410618807,249915310332807878777754334330743437755,421299188359190157498541764094462412344935340151318918388327397828,51428123614927877010618530437350792181234869578910910993676747,28272572905952643960187746518967572984848049180015312741672867727821519309,766329623089144809635716511645498114379512125515381202,3451268139488012611502302625770909307595289932609987496302526663178749,3451282953449040004090640513674264433858662933742958830155618267183615]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 398129983871901744594853574252411311993075596205259679010095686449587833619358205080714749089804546962038655173490246068848316808648309894255150965849102564056359192400583017102893681654097303548380605453677966436917563153124047022192824171351984005110932917973843538542190981840997892619043522049027813387617947822420812194442384815602531061095086104892724523572896471805367394063373870416091310157382815439242650928347056814566009907599375252286081068840624432415596852110016013389638594279245589316122554273932558979205341265766539373393863216978803059628992501478973390818668682212587744317238178472571781531023482279688518804266131818320306365707307876137695359953164447746697384120288761527621478082919255196701554041029982378084134695313302837429927075649487640684023253457484797487110678604701435675254153472558536428542066796769787059818507431429604295429933694640244529459114467644339641091673882832673542524981417239785141818700911250004724960726379764279722544316269882758618523491396571521539186574130684166930407347518088954164849219133585950660918444446349611571200150331839528125821131097165346338260578033541588929424734566356981173140909733654256491737525573563308896187980192225266712925710263206763592753867937756225648011602339597261839225527037844952097519506469959782616472513981819170495715458590598701618510148284461433412591267292210137314892805721156614422059248549280289301224553398500360526958020961790502344187921160748596694249044945278452457952607852385389101905662430793985552795886459351048958223053174186932466823035844380755136527715158643735794765500678486805751397268945539504553348101920548729814061665343807669463421362425382803291807738870470991813067584068540946717433165743191451946718047813247030462894458271473808934747962361076050390828749017180512931989009239485924676977773537410010892260286902295511384436003997239016108933607121923303942090195989300848091986673649520765712424040971846492651738822537956807735512861925635413835131368292417280364806195114471997341492181896354878045907016320416346251892537708097287811795665721750803227254343041475168887574613860778770279424015975986431084865611060900977247472015110303897793928215783461327848561748611081097610014813809476931996390553069174559362717821133241643582110978168135412449904852435488136707857917601165666709943394285380236696695644559470081567454240968809947184658011226858044104437713080862357982119625783144321398659564628523124625422105973566383456176407400146611610432133420338628718454879959613889919495157381247819343182201462414016125372304231606004937284426016799050153644943920474788123155411603858283359738574143571699779572334424949692974674986588445876422026008023282868046360466558074646946614922727226731725309593152115056990695121181813202810394806602213489204722052555936245383766298066290670949344894080643055814966093655414171348)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2287990063768978781201242536517,2268127412109898494097364925007,231608916922003560697682942445025985787223322085945857616286133004685293140687,51427510455060678906149186927999879808322398454287657671277315,421300192818097398209397126041185724269100016325825761252694473476,421300192818085425587984111284479799682950404535328739853302414085,421297179711175718521153836859798931411982244200682696652598033158,232139881090439204602034951,28272761658493222423643126990532621602994561807236513207985290929606245128,421299188334685198640583313466594290703350697183376762534070860553,51428123576009548482864445186123481676285305694114138952055562,421299991901787042751137971382574671022271746036472957750239050508,51427510455060678906149186928649085289992295355307758961572621,421294166064734781561388309872520670962917348057468381589211986702,51427510455060678906149186928649025854362709381753466925628175,28272923421464837166538437953209578017169393033246525974598968002376645392,28272963859737123525551070174701551438769347752656306826369000017079778065,37487819605291029805842,28337333719248204774163,307095494705136548119100180,6277865071854416654956248739722219966504358481445346786069,3451281305333061130631914227461832861669817622290047516547092621572886,3451282953449015469184517701674029494515973371146301581261998218558231,421300192818106377675456887108715167708712225168698527302238518040,51428221703614649551810406944031563894520219281503556270832409,28272842538332621273748021923026234796582993773008303564079814166334159642,1263255766827695813455123735332400299162395,421295572625990923828088678615081584598089391124415887970235857692,51427510541872781018658618135894699503795348387044786882132765,51428221628778823587690855743141432956491126330776444390882078,28272869491697671929614057168990330576507837508220502404371807244754631455,421299992073444502260237045653768424942330792287517271533890583328,421299991901772074782119246940337887984057482223927151517100161825,421295974237872413752853918545172096191905627923557182494297307938,37488251950855257373475,51428221688648872785541961061625831207505481160226807030758180,231612230528675973301228943819704522472026845296819214806263252868416268417830,3451241806795148594961031148709563019945297075071683135631798316579623,421294165647857081599174139318828205870376336403426581030714489640,421299188334670229210062951693454589461451600654547936644999428905,51427731230209034881940175603658703148425979971051571486407466,231612120087249514804961061348150708959843149370477384818555792261645933394731,51428221703614649551810406944031563894520219281503556270832428,421299188113969911199464763536886222026062031072566024229684001581,249915310332793356762895686434809461550,421295773370551030499751634035333192554350348489071328941068008239,51427510455060678906149186927999929325923970229933959726512944,4129911850349087022102288153394,3451289532655103176564953278406385031246996524163534246751897960856375,2060125676673878196547737533240,305894244352561382026787641,28272896459870455011421465519987211533028547981735849602174475173042076475,213351479175073726508293563716667063102,23192507241192065837270311730380384479935219153719240689804015746941590623078535576387,36750094003724708789060,151547245704065414925331941550103608133,421299188604404413832979752537663448660972011781707865316035672904,84416120086082913803270827221932489545,51428197108845419674736387810127387521250908556849692187507530,2079954714274128687559286910703878406126413,15254224201504523285520718379137870,19428586289649781555315379118538527972892380509812098821822903384980142530107548908396,25317301369206261671635552904477474001411522634215026029722275348367104317760782220143,15543233656665835244051916255176697673344090957801330534398200220740514717933092748178,421299992196071083927687437525024517433192153505634699457210891161,290413121363323476848454586721927695932211445521892772162511851221085226187677,421300192450172742723009374431086643854829713447772052730542472096,3451291182377750168515642846131833436625754025011634246121827046013857,3451291181574281146386147708360852390455172723750532749230430628363224,6277772272346274280535789419981294748234069265593188760541,3451291176551815108386892795339461786458765012562821138931235247373293,150207160466381496782370017829389763367704880196178236287321312762241212874098242895789046,17264127839865088862853570497586655374324957975469574963484448542252929347927807244050622991100215922961294674874655538704937436752559103]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 4564909047459856365872553779649215777323870138828938977417417596558138658400797274522766286982337429379622240690447517897983939799569723461099911587049648011272135942478046302180995207735058732962469068898533203831836136221243751560641133684611212067765917165108961467091671547796617907806100000098477701994464054738523452552225314062625678877557628801771234449242608653871958718499925054276582410362603903747934224163678036023951690718648002585983122986223868832254075548269956977088525479329490567668843761926248703177035128728251009588401620810669008062449855827452539988940361536676584908782759090993374331329249619398122919767621011319531949268614877428776112830501018383684357720553328986807100117048883029694926598267577728174943664677643792393301249305977091748820099991429543807002348159041218018731065447186968576751416010539803690606008313686456414211526951135882490480382696800245466060562202485872769084397082750349957265066973162877780496733065526482845744008368204283876341330137325491509728983387877555681618446873015656306864978901897500708304998310385904825346493939160054712819313165125017629870308859767611718699223969513938401006907165502935902653608555177563224231407037826567116752572857522557888173297693392701974251049819346442312932493877089971403026723599975282294725630527970764757870166367567743195149856725861557862479123234707268013257880583855275352367234827402649782695372380911939648631294899332717775922567697102960479339530075390125126110143980292108344050211035860367526653846104239811423786834608298837887266869786480355164854686235244490880569580805416697311996588848694471792369954291160237623215729982295856913409459670906786151819233563963819439104991136379297580404094995277571306025119465029047253626349426545861433761243513838807927035370964824391432409928503486984475968164440161968278055625163541561672176195040443555023496769689036487132952436814650034399112016727959867552815496169190019339688808395824662421855072510316116657241940658210660385803782919206447494762023538802425290995197747118702904205225313363907147541627125894523233329645860724294134364018101135605031488646049648001885577808777077818871869402727617401761282563502882942092365570733088069541146765157333807834372908292785136969911366174514807723440180864426244228503949941626252246841514104776228477922899881179780006935975088527437154327007416768929032278431663336239940354121737241201853237887404940000323525039488341037980667583873778100183313538586185912592660307738221510524255941977680753283215323537895724095912824834282775596250512414804207344746245787727885809161019160275801727596480378838443635551011243773529333812166696615081075997319158152478242270321239274485435584134878720089350229709302827286268718336896872647972530970852323537720158736247298963735501799143759277770048322911101731676278868341530936833716940360005805351238125489978939744289846136199418599050959556666156043364089100848130721643034148776913389945279715705410135538331225227223827107981765808779531127011345530750900965836526808046824311963577892282179973365790674283125382945018128187821518955587653688625845367111267875832608)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6277862078699063401267072177396515665275301239585919745324,151547245704061785048747971907218455854,5709682305021128614978644914303600364648152367,766340952269315082732645785974509011274786220207947058,421298987246699413048914052345742273578710551158237405815155703096,93547479388928661569301018991217807951911171046714,742385841764676364659825443880197850044190024030141804,3723878399419406489255348452717,1043085769889062529465221352583516454060100254556516127503362676438091742652961419148030655860,2109675923079796156216975670646,3451241810009539613953729560683904073169604447689451077484615916862853,3451259913573120434704002258350506832097002648483627405069778324569479,3451241809205947992180965151804254359236851127738879565410145844608439,164842446417963891769063118913651326393,38483072501583221699733814074666268767948621175683882534033562668770000056573036915524211027606284498478857666004,124297747271917352555730838701138886102,85080409288071160260177547784529001943,1361292982525194778237791808919421026123224,51428221688650701089858096132654972908094039868380321301151193,766329623089144809635716481924055068194305821581262298,51427510455060678906149186927999869899953393268066342667271643,421299991705612643724408426406840820754211866858464585189409701351,1897361962859455567759973677698843205707346579555324124321642463360439773727833581,153191100003406789351972365302824737205277316366933814935519603892653217215268706700639743]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1783729214987349553667797822296691932367349873392173134446934992304740614228808546985502391293078074109109799578255398739448337439885697423992710328031937566392145333415942913311505113701949188389740916422227399156249004917834133248117814340621513621676239248528636643975902124879563944841461351289633930878819880594991045579175222843116082537600642088299972746845650652200464395969506168017367034723474525315927174229564504257279967359375552642825672889443121918171419898446098311979288726481337299952534236885445327384819808029015080687599219992674029100408566986295610673660311205348465448241404470797426214387118823421911887322866570352840398724176974151585726610453793347746787281829307432736755902305232999632041112246592062584974161057263977870207963501509484690425957178155084402557136829762844513877337165187429975620277434662020218940288913744157023609049685781581612758213108018351057637216641355151727927540963005722030350846452246152646874986681444469170019916859212686142558437792374017631889942114835669297723607557856326129871042162793550159593048757449291268734815438132179510098716663533064878762931105298157433912762023891363984966579619449678383523577038590945280180650027044649063583195691302197534589103543420672696675346670755745187125248946904264765654282505484333638085109884268343243182195852042021712275233341127969634184311974638097812542689374166741108729158377587471699241381000098400613853270140608656537613080464733612223916384396864883825604048711123701147914494178618402418921789061229057819884626865294333528145298113985389058530340996868394714257174573197756140519394818378797968552352702155112025017055721250161563318534429310224260568180067967810844901923864457981364544608167655514168298945994727699344245629925082751508420080733057034482643399473155087369845212318532461823544681341589897468503518781643029915928724488984521067547978098082190812323866331536332841441646157839481277235802270376741955371989702750657262055230040727607314700856272125449412061530047654830767866580856823976170115507343597923031346567173617895606544879132063176939402671031152197766276205340886183916180681641344704257841456087211193773470313697453332788343862571124625034015946871741525811819051046984101703747794712954391304120967912932294917209813161617444356810550016023758790851171645485353445335908095310771384102871820028116007818452003592139104945253730452134686844325588224419243893529984256662124220342022684548713836943261631288236479193736742079025342209634264722831377744911189156052973296096514555482082113899125813888243370300325440054018814270518410894037202114072416222726522569982179329833505152744490080530433938243011284862400091721393586839163396934346380838473136811491204690479638692941549133530531690633299889449364111081916615585914521498817210493262791285218252163669199905424542089)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11882470961142007952723642821463361339039801275211915559705809491181731709761539456525643469733473,1085401838524532103236560318008354184769393636354651765235024943731102974428901392538408711592239965900390538813180915094256012545809312343735912,3451281303524471181150639865524366442355735108891858161930700340871014,3451241809205555661349516517393787189542473976005392124216814473265000,1897340247425053169235217674648488364000603371577449513588226510425806209587363689,3451241804987245212460434549261721061134220513409209163573382670991248,127330170115406522319273297962407629972603136837159153284192926646291595437277685304016881,70000301055518136687864726350569797298144543242305378636494119858699864742919092103424683080819163127,70000267680721197746895921007487646591686876332855028533166250379080785128259289648130989109368078335]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 597367814889074519253584059799266079517640282389007092439933683914557951432011457997381232290539046663752136238763822434681720063384465430028986814273903727268814579458941101826561497385449926545391349391273051791467176864539285105357478419706199365695679094753163326537500508694670834373039063337547729928290008028116677796083436588245695110291346101463179062561274085753485518551380281346306204069256043618029296741118948524243617912401006743695450643792725728356621063206342096033447514709756262997784957394844510532345194878021778917960194386140006994354383104610587363177033168158428009489648650342828191604514952209109289718492074275185360782640179549849097714478644023369662216280594542509770088967850934464178215322701324693602538855312437026903330022973887271790376711752202410319991123295060094365328900142997659955993039963482422096183719432838031526810308865172684333248894746669624921142962302809580713365239467856222521818707006268655273661744073443018393505554977703596885875537589258543153239417999727599894356273148359044994797796039766225010729169104064321289787409723633619159152435413537669117319625762327531613373941976136353166661164907427071052031372773504729616157059671129344256537354148405004724679329958542150613281854483825965488439040541356051242117769067989970765556769288995613046929267499065638847262760487085006425352474573936187803979507092122095461866341546538099617487837865392592432079701534563262182228778511925868730088880486403323068782780800139187728582005097250039125063478682017721772627379914589905403823907222842593129212971993872565937402325633722880568753638339023612887262616521713764607155157911491562751628078268983371705160467491701253379910220578938174187673797869159825079249368763494948005494989397957673556468484491873530964352499858435310736385369591980550134210180297349522199801596739637024306044312480528625275104345219348702474163011620556698034540464109635990187721885165736011081804525186009812234788762107736318637911310552603944296745957206568703109246279414218804254707866693110544554517217367103540212782443929762351447366190579259320018382039746859779303051537700465793411715548274573529922525215788517028955602114721248681281040053192723049665382996786136432235029866028551300205238059267563626824587300318165346319314707619783557571492209369179434090817620008908095914299642952698981356044511229698608658057654754293490591193216180265573875308183741518726572974028341675533193568639224345512405275419589819913021632944437392444691975312732078327955724707840647599336818188207503124294746946920540738033798514075492554302054374728809672125370552152516384364878477244283592421337580912377887500897004101265694907563184113639406657607227223071898653564287926072545168231942751402338154947307800333725781185676918807132085)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [10304583298561663656052465455251497,1694941260658918598018673787963539605283183201766423282673261028938439841732429240255283970099,51428099029130804257849452875917649900253639256871409250746572,28272977359457315404929999156296414598121742551215273038429007019569856726,3451282953449015469192556139090757560604986629699492101503774258118872,28558900504329010891244407591289049,51428221703614649551810406944031563894520219281503556270834146,51428221628774073528958121543679821924988328756001183938920934,70000501418395171850361869726288758590783796615105553853217185711219648860810200371359415123366396415]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 325056726782394272207807872212542991734194554509003529428648584765698807842038584836497212559749856132651436265833058216342658590595135326900906013322363335951728563899325269286642173750030165941472047306271453222182751853427916351466221479112708484598299024921188675284083663306954201917703826229847732583838047728472093500559367604237179918885426253731347184144119919689211155781066296596119844995547069593293966424416451613846805200735582024577942055762329454109201584676295802214671436158004866773957922219757221418526295006149318691827863191997472993887986487560973226626446884980767788288293318607673253067972010289044956914664828121827062240971249423708546979816990359168587816991820963408995542905086547901699281884995205478171683913437486282407291485042980603294408943679335959116859458844400124211262768930962414319898572579613702367601007014530131639686626239746871483177551008251018186838065767069528139989212028319403769006309538350180414946516910591716447822336415927835364414628694331392071652215335760924248405035941334095383912800345195068733900052008556408844604726739696620846892905535392992150487000521155343807474048242063157015953334180562744944547013596178010302942281166576621355295314721780192482222287712735308870493047174507106234786304620008230974183782705118114703194064229929308782310561894882441852167923244295141432302889838929091208183258021425151307674284282658730859431214524857823391852064009430588985339892138428382890280974809174283080004939177762321783828595271474531677315335657067257153365265347306123988954818033925769371661607703886773310057350568918028808747037268310870272970247497469073738666362914759093196471925306653931715104083925927879062040153741886428478841398506248222004625754718456584317933760894121519477176691932961909565230992858233725778176318296465799627803834329615305740588639222013098116666370816613759667218940950108974039068044855499635826544389116580261050625730013485365839038338044164104054118219643896149202878970842868586139492617608116944804843534047501507224029792415126829830836972850791475652202572504870202508245072219656505455488501687194058242832538007294749242909300917355859147595919559107468882077908839210754605496400797478396066695443710350812105153896982245690377237255412443486458566734372671255816455494532974035819840319467992198736660848379398514429397275583319933131307766950777854951791624490933447086915646334066729298463292601073950331908020806773727390134793457972808241706188570261102642122961188028679982825923463336500439381723310705670692140429118165896259571133594250719854576445608510432599660408895113319768658061276014949658923266783795163937102409048342140957850063391096403955112101707125013546539461581735220084508557289905213818706787490086399809884417419681211351662792909332493253735585382811184392551466994759284313)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6277772272346274280535789419921859118646654429678022181589,51428221628774073528958122208699586877152875065583262110073558,15543226245975326520041859610681282344195608128118689411328340295643519571745829831386,2476107384224474260752938386150,3451289533458572198692622074370365949926284652502672838267029089960683,28272761658493222423643126990532621602994561737897363307728694438377308916,18499419641609104620208491859722997,51428197108845419674736387810127387520041391919172077498057463,295011698492808666714129144,6277772272346274280535789419921859118647645245787178713850,2823705912879640112769052556859393251233232902831405424814432049401946078198711035,33131833706399693424899288573478983894820624116136614285074090809443369724,766329623089144809635716481930101468251927037544416000,421296978574084225473253732444145765152303763377359968987128447745,51427510455060678906149188257958151277693187525957099552031497,6277841126612527278519911517048734606503287536365503693578,6277859087372014463712966725391678850886385106964016546571,3451274723917556307830569082400663427317259980846866345684147480314636,222465522676181211709358861,6277859093948771831703359166473304055803856195121929700110,51428123549067131174078582614768102706369250091517459526075151,28272963851510605222420101641566857317773794077226514606756677636584653584,10385831793732907764429124641899282,28272963881130691590455522641590735674903812148031751971178884219402634003,42186924913388913114013688264786441286442312317870165130439547506656559893,494463942923013096781464342,51427510455061775077000456897533043499054214028989083120059159,421297179686634826087635329245841687922813127702625791342168949529,259946060457370807347823388,51427510455060678906149186927999869899962542853131301993857821,51427510455060678906149186927999869899962542889195283384910622,51427510455060678906149186927999869899962543465726404432511775,51427510455060678906149186927999869899958115670578009331516192,31585842524718607136513903260328930191477408609727734244545356468803027745,51427510455060678906149186927999869899950736612649554030347042,51427510455060678906149186927999869899958115310279042146026275,51427510455060678906149186927999869899956639570753142697607972,1897340247425053169235217674627531891487507085819843477522912016886822826996155173,31585842524718607136513903260328930191477408936586217314810255826299175719,5149771107591420057862999055760063633598915077863681793870531784885032,33352689589496991466097200761071848707304892219383130201200565848304567081,22888965226781795669939145807439209650772343079668837036623647815352459093788802466604,15543011306906035562374903190548741255065390421760222518421026986651032638001917772589,38874086666929442496045005450893469069265780011198152158664422059733697326,3451287885542700465974808485417436207869536433158064601081588965720879,28272572866455512780475879827552018932812021382173741533925262754447639344,28272572866455512780475879827552018932812021382187045473991707417600344881,380875691079976754523119418759965123942578620230390378468988367964171219452722,3451241804987245212460434549261721061134279953878630234048325776622387,2831116606590828349276161099899951104748128524930790113946516928112621852648817460,6277772272346274280535789419921859118646654451668254737205,421298987246699413048914052345742273578710551158237405815155999542,788460148746517079544019606567887219971993333983492204752416144165791985813306579095414874333244067169130,22828968279447571764557740309985030421542537922673931838153343771450701726204677866350,142250960196123145778595307631416434806968811073664132669383040068868930214146357693301697,3451241804987245212460434638513710491786138431578166004635085772702703,3451241810410759194543759224061153776471435274562627138503748089037819,155537120191653729556946731559141426172,5248098269288710157494095184284630201269983076065205554792157574603900243170645783875746592508024318601937919]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 269114184095204549043954687351092211777050516225009340550681999213592144775050973597511913593995943130310357100074901221364886157674270809874028853484345239963055828181662411977687922262998425156050676013392317712328932672587864778322390749682687438550441362175473187019353070063731011042723967286508620958511228703456254884064538041286150385393609802165128552842595810097258557338409934424078764813182244096481952737684435380399487984062079941031286964370136619334308973662812981673147713287592087308740410355524056764805209803234118349691036214791367693196956932310292685133761997973718871962691375820797913968050385522430837953964698424879627117564911029411743354615718465031017290939612194860170516286050519329180008217691423927199344975364175273877646992344510784666789873596488559539634951216227156956084326705440622198285052133189755018422657978388537519508352088261651625018764215619836409696047861858082413934677921049987118804457714637370126876083208143638034124852965026029366522118299445669408418213522357416878751640578957559505344628786770530169171125497782727458925008686050011699388709160790040709639082611470260505696628183254941447636127684829349320647615914630909176957723358411222992973237137030642148520570111092686587832089987938643007604859825532940203385027818604178191706678315144706373931988311513675416089543110500771029397049034438411461250101031519733585423926491727462551077268591423985557413092518886007372611817103127364987525558829205553022689576179394585807885678053736089525732750655067298794547396337864485293418797498424244464168673814492661164012498740350469664201554610810114237170978261708360997736196857497343969828238277737064955839063713469720512175411557193737789025783041124831665002545265753255713930002125537532082597674154838636633435460058386631811166970041376023762442372125514678647470432224041082925291059953861620995503844421721376635832777572618299627658175730740318828785786891536281578975212099632233920489374015170307509842938340591023682936870848809648278993301661001284377688897463863967677262627646195432531180385867131940525305204329432692536099043593404067947117691947797926181816153768156612202201648282634548280252631940923856146957495349364383090592006605768604822245781536507220188808981239020760967579906254043304982150788131884403266966171360531780460723009644749917410438512623023685400808004537045716312748663158944317593483496441593097617123338895647227620017731017053399202210902764175866066359013371289051428921750812361659176990209918137307138947260512392880685871465662424947426229562231658792597444947255768915539640578679387883343784377331351192852468591166190408931827765038621002914828157196128467438577762422262791033378293348671615500534283529660025157996460736578106545739132209046202416882459341542870672978494779356802811166093011438338791030697189453479558473145927116864399546672995998392950411230198838270313368957481493643150758232882321711913616058375544580103023811883784337143456552725567233510338801751781257188806716047373228445713026188286317817011498912756884521407695875476852)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [146896894968793071845748444816874816573,6277772272346274280535789663399926599397021131533765068139,6277772272346274280535789419921859118647501132796246902147,109372082474291199731175215443711408681372164637885451292418191090320232386645100567445102475654677894,1897366485104409975591047315756992473656690445326988453527661220023142687641191816,51427510455060678906154634769914358039172087061720676709975473,6277772272346274280535789419921859118647663262382832240116,344690663193315443453253485945846680445180376507101240691885817015952112633343]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 24793306217023538192503742995513718001992930881981257599744150191225699578455473652281639642879052114023074821274309707896865228341951363259853854340414537366255992908780842182638474621156909746758227689379972293327021497767893902555019158660771158563563789186048290901675494915929965853421590125992510592106318733391381044512952234401290864582724675447062798481968772812703229880704199743545838715322890580979603741761896293058130442595765208769941547927586329877533189828046185598427441529540806314624337477090141053358092007285135273568207497819368153043984381623734511989663407855786399578003556581665964930386540511826914553066276060405108901996940456607691371001910277671280763952809776471436218412981842331103293376996189550197295583713697724151889015506496560566686225733964897056643444503809836465326819804040672391930122582881011355247542216231864705839819882633392655437665085106006382389636286261699089920733708632798770418541447078115480551053804865588116548443536392734535317548480896105766704453808630121630946311222896225822186162689276496922729596629898644393422022790738319795404617011298561820273692854997619351773232158653386497338769281044193860688770197559313767443152664062856684998731602700308490505226180066440349225790057132462798415545033306464558571938124298808399119468043415667871854319797918501726846799893602879124910116672932334997106479822655382181494541925937900628814683610728561531565342860607303628443140366773005691561416807388616948036219492976814618047146330051540861836675235818634201150708668138714687200207869229596347243456358827887261057590177372525754628627351459721821166495664774748871314707339542451174249243355273578770662294503564309273049322156566287463303494133950779664732374865304465064226425465679815646263523032560759537307447265813015799448423194988563351452342151872063371992066621262550927591147681519257500082597611877104031240249233107755256528250416484154287066834865442762654042755536321161367056386044835008661398424997654470704455872484390933947579260047275404716888035480664349523652894264892970822872749396328465828554227233170888256088364007658802430024932004075944333949295654435424635071552047976007908316749582647005033644264262164670202652165777293673939065403443116176022739891908854039534507002651622199338074041913989985112236830436942640526483264350538893709580505393030968187921394655670977839656929744272888570488867498742408743075145556053303049954217461905530267904662121599794635958655974230090699594749590328305050876241660346673098699126726616764077684248394039097841361982284736274246481209291257779402913251378995411305717031324283281468413220429823985093809608659482637194178557779338309103824483405369122548408228181792090538691904352112413054589940352266317441380658004361525)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [93546096568499122269984922109870003441665978943430]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 455 s27 17920 (Replay.Compact.unpack 455 17920 8985681525896384236831566429396380320770076438306393920323576108009356471152397929309857743490437321509091082496718242264765633501784707979092932321712153087065475221963303278498374435892798678907800622096380625210944331288009674331040462501724248863932568075092944661197616590951952143542916417341202086441828862097633743173961072107470822283503939144537495087541535286226572233256591561883988458525348008584379294902654019016991510386332115532633742644906393220748609069590286052645517757059001013140218883897753352388320683636105339052400123858286441454710922687166502613010906628356088011740785015895718018985792227902086066563096617039377415852586013431110878430809765158811828419730020293663049577289640319899398900484934209674470359747787523668093509570939232934131760954667512580990581688201999161544707004694852169280353939018543945279191106173275432738917251942783144685752886285321800102068407547061813983550783152916591878950857083647535521040039131627924045592440162040434503790194913628723694706635915635679651620106532919580333534059289998494645232093154303813279797965531559923118549531636589697429474501715916409084629241678011848515575347460749729061620882075165478433508201289947862792200176510722425540250256881541003427186198271062088269819938125062178972842654008200352815323174847562090401157727856364362571154216198192517100918952672637570305177424677264598651907595178636519268239586111318891665533999274665867385737802335960523059950648578678024882076363594714802880844111947708879344500159408207762682013328809445457645646424221762393747452794977336492346948287392762315698734620020582870286392818700103557936699218021587239472087506974636711854475226486968145933712368563865212438710219081120271971646858617928825983892900885147714964396917568989431728848535291469748447064207656572628438610896997935249877380989281144870460988335566957002159712744241286321681954366394595748564362815305782449724814558766449289587237783552496548216304671067171883187951489653437861556298398540975083607661757880971724595151425912957441012563357934801488055837034626551095494812086443755046512727796247831024422684846267709894703034849631782348064220502457018576616250850754098518466268366619356296885312066192763326594519610218955910870725646666728016035710603765655970636196393697034073114857879389630976428907697360858805184971170573815299027407219972092981434957153219079334110279521713287883278532499861035923916392937049121114938533615690442894394570722342321615484518045184121585210431928984545800548134072776868695864038286533)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142097599848663129192608446771047995644897956999792826691616768 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18374
  rw [show get s28 18374 = 115792089264276142097599848663129192608446771047995644897956999792826691616768 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have bit11 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089264276142097599848663129192608446771047995644897956999792826691616768 : Nat).testBit i → i=40 ∨ i=45 ∨ i=153 ∨ i=157 ∨ i=169 ∨ i=178 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142097599848663129192608446771047995644897956999792826691616768 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142097599848663129192608446771047995644897956999792826691616768 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142097599848663129192608446771047995644897956999792826691616768 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=153 ∨ i.val=157 ∨ i.val=169 ∨ i.val=178 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
