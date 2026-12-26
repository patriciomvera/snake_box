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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 11545744547843))) (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 7379382255801213173892))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41234571812867) (leaf 111609893707907)))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112711552966797))) (.fork (.fork (leaf 7527046280383705464964) (leaf 25840603766799)) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44532435656717) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 88520417992841))) (.fork (.fork (leaf 114908697059465) (leaf 114910844690577)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 14844950634499)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 99516339626131) (leaf 117108525670547)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (.fork (leaf 84023517546408279781031942) (leaf 100615985488019))))) (.fork (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 48929945346069) (leaf 31338296188949)) (.fork (leaf 48930482233365) (.fork (leaf 48932092911641) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 1269787) (leaf 87421711769747)) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611))))) (.fork (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 1286173) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))) (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 52229017165839) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218043535)) (.fork (leaf 122608365592727) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 35736342749213))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 88521357631633)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863954589) (leaf 123705863954577)) (.fork (leaf 123705863938193) (leaf 1335331))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414891845003001860) (leaf 95119098552483)))))) (.fork (.fork (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 8412526040113556504708) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 127004935774371) (.fork (leaf 100617059377319) (leaf 127005338443943)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875364007) (leaf 97318121824421))) (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 128105521160359)))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 101716705222821)) (.fork (leaf 101716168319113) (leaf 128105521160357))) (.fork (.fork (leaf 128104447385737) (leaf 101716705222793)) (.fork (leaf 128105521225897) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))))) (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 102816082665643) (leaf 129205167038635))))) (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 59926672416811) (.fork (leaf 24741897609229) (leaf 59926403964965)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 33538393350181)) (.fork (leaf 59926672416805) (leaf 59926403915789))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 95119232770189) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 130304007577741))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709974640019669132)) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 131403519221931))) (.fork (.fork (leaf 131403384971431) (leaf 105015105904783)) (.fork (leaf 131404458746027) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416622097) (leaf 62126769446959)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62126769446929) (leaf 97318524526761))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 8855301943827497320592))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 1499191)) (.fork (leaf 105015777091751) (leaf 101717107859607))) (.fork (.fork (leaf 135802102669479) (leaf 135802102669463)) (.fork (leaf 105015642742935) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (.fork (leaf 66524816023577) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 136901614297257)) (.fork (leaf 136901614280873) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 105015911211163) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224218816401005428890)))))) (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 33539064504365)) (.fork (leaf 68723570860085) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311925) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 33538661785629) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 1564735) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216607263) (leaf 105015911309487)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 70922862469153)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 5839069255) (leaf 4899528711)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527))))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57729796874311)))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 8560262142083443753096))))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 7181279307))) (.fork (.fork (leaf 5167996939) (leaf 6107521035)) (.fork (leaf 7181262859) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 123709085556937) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 63228026200147))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51133264076869))) (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 121510330785989)) (.fork (leaf 117112149942421) (leaf 134705007206597))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526963769431) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 136904298930377) (leaf 9150562459341049888920)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67626341195851) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725718605909) (leaf 68725718605853))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949)))))) (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 123710025212113) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)))))) (.fork (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 8634112179769926238370) (leaf 1876069))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 59930430971941)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 61029808136231)) (.fork (leaf 128108608643271) (.fork (leaf 135805324288199) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 108807751456828358694338600) (leaf 108807751488355205487591464)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 61030211084363) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 62129722712109)))))) (.fork (.fork (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 140203773485231) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 70926084202545)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507057856721) (leaf 132507057660081)))) (.fork (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))) (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))))) (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16846348531) (leaf 16577880291)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16309313747))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677)))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440295513) (leaf 113643749955258445950943320)))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))))) (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743041) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3211529)) (.fork (leaf 3326217) (leaf 3178765))) (.fork (.fork (leaf 3457297) (leaf 3178773)) (.fork (leaf 3227925) (.fork (leaf 3277077) (leaf 3326229))))) (.fork (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3391773) (.fork (leaf 3359007) (leaf 3195173)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3309867)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3408175))))) (.fork (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359035)))))) (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3178821))))) (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (leaf 3457357))) (.fork (.fork (leaf 3178833) (leaf 3342673)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3178841) (leaf 3211609))) (.fork (.fork (leaf 3277145) (leaf 3178845)) (.fork (leaf 3195229) (.fork (leaf 3244381) (leaf 3277149)))))) (.fork (.fork (.fork (.fork (leaf 3342685) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3318163))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3178857) (leaf 3211625))))) (.fork (.fork (.fork (leaf 3228009) (leaf 3309929)) (.fork (leaf 3342697) (leaf 3457387))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3375473) (leaf 3408241)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))))) (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327))))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (leaf 1138695))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 10200743943) (leaf 10201653272)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12885426183) (leaf 12886007872)))) (.fork (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871)))))) (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 647179)) (.fork (leaf 1695755) (leaf 1138767))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 15301640203) (leaf 15301959780))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 105562780467216))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (.fork (leaf 125353990062096) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 105563317338136) (.fork (leaf 10201194520) (leaf 13892780056)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 95668115193886) (leaf 98966650126366)))) (.fork (.fork (.fork (leaf 105563719991326) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 105565196386356)) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (.fork (leaf 116560312827956) (leaf 125356405981236)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139650057355316) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))) (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696))))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615)))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 29, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [20, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 58] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 0 [23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 4] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩,⟨(m.upC 36 0 [52, 4] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 36, 60] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 2 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 17 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩⟩,⟨⟨(m.bitC 43 3 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 1 (by decide)),⟨(m.bitC 45 2 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 45 5 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 51 2 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 51 5 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,9395605509,36243148806,37316890631,39464374280,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,46182978195472,151736094461969,151738241945618,151742536912915,310099059052564,327691245096981,433244361363478,327692318838807,362876690927640,362878838411289,433247582588954,59379802542109,332092513292318,340888606314527,464033908625440,340889143185441,464034445496354,464035519238179,94568470122532,367281180872741,376077273894950,376077810765863,499224186818600,23356280873,19596021802,27651706923,23354118188,27649085485,55572729903,57720213552,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,195732667797560,230917039886393,160547220000826,230919187501115,230921334984764,230917037920317,459649822396478,477242008440895,442056560644161,512430675628098,477242006474819,24430153796,28725121093,20669894726,24427991111,28722958408,398961164933269543421546570,55572861003,58794086476,63089053773,55033827406,63089119311,63089512528,63086891089,34536232497912903700563,178141555494996,204530908565589,178141553659990,204529834561623,169343313154136,239718501879897,204529832726618,459650896138331,486040249208924,521224621297757,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,521223545458788,21745864806,25503961192,29798928490,21206896748,56109797486,59867893872,64162861170,55570829428,32174977212080062009461,208931102888054,195736424386679,477245766996088,490440443531385,543217001664634,477245765030011,490439906529404,472846644777085,490439904563326,208932176760959,204533591281792,270505364787329,490441517404290,486042933760131,486042931925124,490440978436229,34536448719079703908486,244119770468487,244119231500424,512434434576521,543221297156234,512434432610443,525628574109836,543222907768973,525628572143758,244120844341391,244120305373328,525630184984721,552018464051346,521231599505555,525629646016660,516831405510805,552017925083286,31947657367,33021399192,31408623769,33021464730,31947067547,31946543260,31945494685,33020809374,33020285087,33019236512,26577834145,26576785570,22281818275,66311590052,67385331877,65774129318,65773605031,67385397416,66311000233,66310475946,67384742059,67384217772,60941766829,302267762492004626020765870,274910391472303,266113224183984,266113223659697,266113222611122,274909317206195,274909316681908,274909315633333,257312835670198,257312834621623,257308539654328,556419732115641,547622564827322,547622564303035,547622563254460,556418657849533,556418657325246,556418656276671,538822176313536,538822175264961,538817880297666,279308438048963,266113761120452,266113760596165,279307900653766,279307900129479,560817778692296,547623101763785,547623101239498,547623100190923,560817241297100,560817240772813,560817239724238,543220758712527,543216463745232,279309511921873,274910928015570,274910927491283,274910926442708,279308974526677,279308974002390,279308972953815,560818852565208,556420268658905,556420268134618,556420267086043,560818315170012,560818314645725,560818313597150,552017925607647,552013630640352,218839483159155665702949091,30507002302834934255472677865918694,2317670402008590994683928187113,290175846307156131593326827,35421892403824187412718,295012731564574974149791984,2476109802223759500190707257585,3367337155829698736959615799538,251482546378130106297258228,25962752021863695240977312612389109,311907879299243541086212343,23909610725211147211000,2416152826,4026765564,6174249213,10469216510,36780085504,38390698242,40538181892,44833149190,3490025736,4026896650,11543089420,37853958414,38390829328,41612054802,45907022100,120960507810069,129756600832278,116561923903767,116561923379480,391704363136410020340699417,391706724319651455163306266,31289353326164871090459,33650536567599693697308,394124871286943072905269533,33945864629959086248222,200133935993119,472847183614240,481643276636449,468448598135074,481643813507363,472846644646180,481642737668389,508035851194662,516831944216871,503637265715496,2525699939344351588937154498857,2525699939344351588937154597162,25962752079892577304348280902127916,101210296622,110874169647,3050428136091370625695794991408,37635807919851809476914,305892768649057683332469044,257527913381994995692802358,111947714871,86177911097,111947911482,110876397883,3050432971794649084212494340412,295010370093067964573847869,295012141304800008190693696,114094936385,4209126706414113260082641113410,473913975381508598435877187,494455678061052546466844997,295012731600610359648588111,2060145022143449308805405741392,117296390357397353511685126152612004619517305622865,2476152119350389026202514690386,2476152119350389026210031046995,113021456724,82956423509,102822875478,696982703006230876627884922821027457634650,116243075419,301056917940763964056211805,24989077512599129068293972283920734,2416744296976998214624686018912,3793203039553154290014651683169,291385511383846930658562405,36750364204313750999399,20771653705709708026163038458679656,461828554846805749273661802,85080409585223917500413821525277938027,291386101679666085457367405,3060342529211794655077981491566,102823137648,30830500685095895032031022117589363,2416750342639168027681126224244,102286266741,113023684982,102284235127,2436495720376259463441191375224,30550979072081988686203,309521760131563357258617212,33208120860016988361085,102284431742,3773395991840173693419877044607,696981374102783336584288512231770890441088,30551231273664879989123,110337495428,478750269027835068952154501,484784271504135513069195656,3819501137640591754,696981373615926277934134157719443315626380,37783490022612003590543,272040926715923665818489232,301050571450086497807700370,308304126367774272855937427,2525627403204806843238224007572,2198811231504886504404969623957,162185370026511246986551563982979010966,272040926499750894441730455,113022505368,2535609513438380717716632736153,37783417958417406103963,309521760131528172886528412,3783299521305122794240196153757,470287788290532664729211300,105505984933,20771653705709708188292620749050280,8600633083084023788327799076557226,470277161668759962972721579,67797605706495997883648211980384342447,309522645683378482124132784,2535602259293131225968621687217,102283776434,3773371812585659403319760785843,1881890119114936044387171766708,3723877189608053071708579172790,309521760077484981921518008,102823268793,461828407236833154376339899,3763492480381354750471275680190,309522645521242297663721922,10304702164991478401066422056653251,111948763588,309522645683343297752043973,2535592586410618566281518387654,10304702166201142054406405964435914,20771653702081897369456455469699537,3050424501049752422387882791378,37783526058004213338580,102286004694,106577957335,111950074328,4129922732009881355041239863769,3793203041324257920268678074842,102284038619,3773381483992414502928971338204,2535592586410618522293267632605,2416724951802412891149093212638,3525797111177821447951515521503,308303683627891108053062112,301050276302176920407773665,114095002082,299846811385288063056613859,295012731672674566863458788,3723878399419406515654096589285,2357267556681259363553881133542,1881880445346907620353327534567,2535609513438380739706865816040,33208120860027728302569,3179184781543543384335481311724,2476106174708268746176029594093,1733320387077744279796490441199,2535609513438380752900200042993,297430878405763610013012466,3050428136091370625695795515891,3773381483992360453135567819252,2357267557714277038278685790711,309522645611285703714247160,309522645665335495506235899,37783526084398935413245,24339961183164980636176186984206847]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 11034461107482945001301755399983880871215443261272042396612649358936304003699323982272895679498129475017306612304054519113465002705456740413846031095070660814836275428881083320621498368567596586250195716235018716653600790710643678358201032779653288220187840084449317092604566998984133396265225069667445131313764532300373044395474616838689822357342825482491394279671609882125888531542942078190472724170506314323021475623907556233671801109220473802535405264413778749428255402234113949346904752415053302563279904824252343661392782863983685274361753876328083112859377374125280371923873159923841422781516110433640793794388611453066799704463993983099402526050392267742069196906745521372931692791598422718770432121362906795572611534588706676643563708263175849560832970438749301308433652721509273586764367861036894211672547696578653149972770383085568857903102139501643341711981194868770587472683927184566399740152644270517622039862510394321345196810651817496204628266078891695333270593903096321502780440764016352338546238000330302455606862170907544459823046034527645805772503615358618341252508232608709808887339096400314476044132635959794784437529946540598483086880843443745049532267316381707859220263376137255002581225037025626152346264639605037866146975277414372772882252863526552510751241236482768665523679892317552487749304960708031280597175682913319109242128245047506725583068738152292053074253165204982097174860859541978831044567265916777649625095480957199252510865347160722653286190465987145355027126265590684050206588408715568240853585076327382835366391932224473334125320210987042131818185135699407821647628567427351155757175451355648354769515626602259881813997501684902885700566365988218478773715269829090105115009444159157117805588437335843368877413378785294664086974060368639021031129312776075345984394038160973284010851297682576426191106131681399611785290033116042556517515701762724780346151472713543783569972270927652792969968062429167090520442649767686318753227027531783132294785587766227863679071425582920421270612915313438144020199891799856298738336090781231412765718266054973392932224845583175078954791884559220965092679869571091368112753832642869008856691067262111688443273317603373970227424183543345209184907706821079115729677384158438075125869147051205595644312673568355784245101068374678998381917654378610073381729788766413614626037199805702964181037226648388941526180670527925321632953080784138857626446112841686608395008571550750550003844410271355578068773352309322012699562871089007256520874642286941380329873216518738667985666820522184495735554051760089748865876215594328053759141824243781101800343816945695210557536784366783072354390110182534262359621978320169223520228387640742978912643864875223579236584056618058973438894161995834388858699123025168101704521009065023999761447929647185999599352673846871868890152259976212619979556141263260404778687918478151041964125010646175905784918333916042337235223644820909123752768798307727779072371953296670251062880577580090059820788864394165125350876979029973094716806850509088790980788808798338535694009839043489302987141008363891381101142487370569271294430969104673414588261056215015514372383849611393563193018190845173093731233157376716006713810292283896339149565315135442353689726694511501611140262322564918537833909764923717529778329406741069332310039168678304831801201005975389565267760006664956787119794486302727077444554869701975735792439859690736010368242335632928300176133964146223179689034032176897096260165836013078421150643471646758387372443736703368558758923549649661820464205663014818069180120851300784635717829966806840501463018112945537379369245196941817510326483555082182318218277362930930180183757997802697592827085607937622357572000609167650494731334313607986459650208668318802548445083394288621781858725137174719800181878427622224479444807035924534876807454541542192067648697893704043044961129103136780005853937765476834432649883188373599052479590636956239516141282249104463909755041253906560133734062057486936355904651876619204769787350736639475332137087172978996195626512669058355072793760304967558590304214514418722724645953939250019604835613197512707704022992404416795419482197987278154463326445024314204801006813002016126300007056600690331000571598445516822126034792919123420109915343408221945721985681399473052730207076480640094587232874036432792538830064187095173504057227350171648524290)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2476107384224474260748643406336,309522645611292299977789954,696981374102783336584288512231770889916932,3763492480381408740881655828997,302266581756288516842918406,309522645611314291016176135,2476152119350389026202514788873,101212262922,29856974740725743986936139547644427,3793203039553154298817187156492,30830530399284500837764638853992973,5397395638355251557166957296275062692178432526,3179170265135377921183987667472,308312391481982579375968785,571742174276351265276242215810086587208210,4120019211105230444888229417491,2357267557714295065874019062292,291381673758449879160754711,4594126867935236635,24989077542822864908519858592584220,3773395991840173693417729036829,70456386216624323759461067773664432673,111946928676,372358007887384040822149670,43204940494870398008804077117526118952,2535602259293131199580342620713,37783526084388465644076,37783526090996810486317,2436495720376259463445487063598,2436492093598800619557962945071,461828554846790351815905841,37783526090985535410738,3050356800613450082208637424180,37635916008439206875704,3783298311641415349487571767865,30992789678531565876414272769593914,30992789678531565930457468298039867,116242420284,30506011840789780536677421177147966,479948568225676996370371136,30507200398640320596599042828145218,301058541254246842370396741,30506011848043778176238361639555660,2436495720376259463443876254299,101210690144,250275244286140389312664161,479958604479581744309408355,70457359891139638563532955323616924262,110873776755,86177714804,696975387951878086046353748768250269405813,16795033614405725789922482620338809,37782985586462482764411,309520579431803470082249340,115168023165,116242682494,3773381483992360453135567295103,23204007592447390939370031166296704,1938453072505124126963317885607733932200583,696982703574227489305465605738508566008456,30830530399284500837764636974944906,308312981777792938081489547,37635861965243678429837,2535607095586705433272448357006,3783299521304960605267365434000,114097164945,2047375332365407694500056957029573159162514,253228318989209752806616308309103350424,696981374102783355927101626065835537732249,2436488466673677722497690833562,691534197451419366315262964140858274222749,195868859424670205243167390,3723877189608053071699988222623,101209379488,276871759909884336914338466,276870283918123871910335139,3723878398533908688737902826150,30830530399284500837738250574926503,3763492480676610742045980365480,102283121322,2416716485631858346873209131693,2436495720376259463445486867118,115169989295,3773381488715303467134850044593,295011403236850093464883890,25962752021863695313052498836361907,309522350517419321306485429,577186692633903738565231746518846430974649,301050571432061101766021847,102821303149,696982703330828645146361929322973008728945,250273177998804856796091252,93547345491900666501897649173048985145458369663880,766339856142994527751654637948822436169300037036577681,3783299521305122770042350048146,3763492480381408725488492254099,6277856086176974935232381893916947218617282879657992426392,1747775317240073441326516306448485392192426,162182611182995848227488868237893604307,127330048706025021749617794312059417090466508985472158741875287809638713950276912080655359]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 300180881355768439850066622174641384550465839659027130247823534998738366711897689558150205900514543587225809665383343579874960887320331386483466800515704252576015905409988582361558668016140648991554842332225772392002243888671642079929069634743619673910714976078921882987297886421745282050669435145154255024623893930707506357554109352136567873794129273319012903468821831571032736596096947984435829314934905328753417476295830265288005422307834060723267441034184489401523388246723169570111095488027792532955659540516458601472362102408312230509044828936202449042299125237988306898569632350621807165150711659964518110459482625987832052190164805415189251990985043136749574576877502131267447385665281746410747161572310700139272187936357693508555943708860521660239442220997651156780689561598108979908915543583011251237712712893434503313845960237144958258899493995543128452079634526731757037978447205909160744956695397885208606634280560304058528423452108932046436678301109885126366750326869947755088943380159293629236660657482713892615878791083926048412091899745056449652423021006224679822198051580266291563290960602729675794059090432131808155768307636695939625060142684998658572232633128123334309584338230402292932547912236027536258874312993408660167526872307457083742590711851201324932166850203389867526050443818306324922989875896967480319974970331699809527947688828039948834226590469534015590134940966988617375830981974420597242814798343456322306906143516915705036804560001238712102508203715112610573857581289089763574348313930944953235055853756608279404231448168235255457590600473460728367382037040372007934459172635089042131742718243118066548945795339879485459527086168614871275124513972453362845456854907371785536036462037395106043546350290296194739546622840747594228370083073798974308283881360853663148083727673750293217385346175665553992323085800265948025910183827778357646968366527957214585700166500108506064729303610648932069605128401937772569034650149118621216426936094583376180134182141070736085365567002462145960440683828058201065228432255114231928845468735655145684937830258887298397303193659186992889108884514639519365579592983800840483287684458004709852301327179550346992405319142033511141300381305728024144644743946512514853250948536320572775103088904980379692868614271416374362957730054384598763178088517672022277126373641382261805045073506875605616829682423477928424316567264028928036493552829170315150416567426354120264482029051184825389106293952424142385567624392061853322290115665909138814911878067993972039042997596291157408594883875120995583613248259254994568135957067291629914211135320189557429650993520005706688163921317810098000820322669381837585747860685732990755805116209081890060090207449402127189154037222574936539204127494465135251816155320431930690143314549529049283544349291984485318222632198973074743299582903421005357060731468428477923834672972332595948815287628543876771508291610012849083838493962238725792956071881976198777239925643008819000413054377459721945963469621755529577089688528452352232852466600707159909969049639253009597340136259077520521962947465932664353609423499560849874277395569652971497671783464670400674624302797295434)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [213351479155282403686396023352931914768,250275687008242279992562711,30506011840789780536712618435154968,25962752096817538850997489246409754,111947453485,86177649710,3179160593728676871368181158959,162184964378319173067663356096038966349,309521760167611944681116751,766339855072558758222184727155107959082178684749517918,250275982228220416476812383,301050571432067701251183718,2079965361398698948907810526311,6277775270982437085624616821781270440749976993119428056185,305885979580635437107123322,114094019778,113020540105,86176994506,3179136414621700494063458063563,110873253087,86177191136,2505817945167323387350517880149,6277865072220461108423666728294256610529740450861564728663,2476107384224384171163372852568,109799773531,24339961177119318538449306784011613,2535602258997712979467032630622,2268127411667032521142139196767,461828554846790343225611618,4169536812676645655884194387321,30551267284843675424124,309522350535497504375313789,305886274800611404637607294,6277775270982437085624616821781271651446774161394802005394,421297581519228604086783906760126384760963969531961445865116571135]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 43128720658203607986228816574848006791953754968390870595307296247737292748794316154488109243063298732758014463382396942197675079266235869794853723922871411821642162388101201601245004910337277230166576122671084379809112886650932696321075172315728838660292348511407933940065030982937566364028398239543630352443152376982736823827945097207294827710678601968392315865706995630243764598537600580511637615080037977766416016338590477265766479273841331318336473950300263088305069090695754540839084426445902459011867546092797507578355459938196854266509134111092173750976669309444654000195202404520650566851408216535618036016207952122562342253179088511989850758945544131370947912671780174661664426463414045150643319853150113372968582658741239421951181995014520155172727393434446950811428845240734494530782315259933980977213950214747122377848400927062536261871707623317452492425468200493960265976007132136413791996329099593606967403152087920723284807348906854772311235047475493062328222183260044076930223975062786420934081416004448044727205894716259518266491617794495929172685140832605217300425114437576626402545489269607473936619417152816240003879385594874407708386784467104355076396338960202235406805587950996207466110694154781184358834193240688939942610422430399996347699674251735564177358509282648632388979943263289185389418233407287088250045544971602089376239439257146921482720091515203739041944880405136240304617048934114829305772542333772319368618620527683110421542333432293702129400966465839316403113960674206152490699619968172281684050932209437726674662730936443307446583117761374904320322047165697663571398602460758049972609648751809172502249706505583274824926076852114689366311096335950330515242631765393345227686752861168209714993930870298417224875990072316413977176625465076872596495161101991248753142045714680984584837705097681839252963106057335444354981208590296659211541288313591820059325308434702915760416412790664688470511227020762949452466349869865881717688169773729878876033496077879222682452314848900941753356816536516753055469795624905960326642030555954343784549019166075146585359069603599859325240944907325446733432130414671193768372994081462427387715946102132149612199797893956009745006605459962022632664485034092297660759644722929077428495973660867772932483677321256256120455141153838749751117934611339377011538617846925992148376859501196883824471221966489460950476599324518203822254147336491663435439540741495614314529076025934909367073372612233149145403003704126333397102314135381550838128883367439123335093138142896449458091577267459076761409539426392627707738769300274587254260201640747747546411840352132502539162321569144109158035093994267509161709298966282153084895187836181817299183290799672932048962679235862671084855472571867162701296708975214031109530374535768776026073627262911451296130503751698617849332186354258218003253659057049724680407747870346638820265204648748690794557778780018125531794304340969766148105527828749112213765047222326532024939966891464)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [372366714822651027402135050,372367305118461386107786763,2773151323824055724554484061716,3733781910583041515824864040469,2466199027616526871086307972631,2416686261748444168401519416857,116241765914,4209126706414113260084252513832,301050128710203334347494954,239270126800780247130634770854611949350,25962752021863695313052503131985703,85080896313544063617944993504364599108,105504741237,67797605706496000835523644320311875449,2505862675569808703868814104472,309522350535497500080347037,93546141251659945929417264786083555828779590260641,28272869506508619188043899010020525630900057355180214591452141338179835812,34831632655246777522086,231611126127957183462288211524277381711087217476561638214447019397891105396650,111949289387,2466271563903663596975080740780,3451289536471482919031230941086969491109135166724319317667468354688947,285340734711801393967175605,696981374102783355927101626065837685217207,83086648750900355681845256572353124281,287123632921345234632269049637967239100,2436545287220325404174139561917,23204334447303388507430738125690814,30830530401702795198825277953578943,84416120135595684984141948115236296643,489630011036498777707059141,84415795448678549124482310457865508807,3723878399124258614864468776906,2377056458551455663814051928014,32470161148251430590416,9220223581589710578770566136371729792775702976441353770966,30992789678531565876407676504610775,84415795448678549124518348053125011416,454574999821002989960435674,29856974723800339718409370964760539,37192743583977506772957,26043881735241000870702729293338596,30992789678531565930450872033056741,696971400267890731298734947268478200387559,696981374102783361978372380764608531011561,5709682307680071592390374242083761383137515498,696978714916565614411619260658350283692019,3763492480381354750475570649076,114096773109,26043881735240558347007742719268854,23909826915584906827768,28337117550869238257658,11151701220486772728791393859417607025205647359]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1248958654747650595585291272848159559065193000155276182643066154222327311140480783674260019173771591679412743146544013969305766730586214672230378528434198066008220593823327494314885233719004445983940646444044500597945012293021937476086326333757995170347854381044384313769667529220900730657414114412107901157460959642837269626518382391966195714242063905394171309042207384236949904744008157331360476870147446007636285220947819218301083049232118908574714240256555094883637962442522976096096547991558059536051672665770518799456321929628833686424793614831330728402621418547886571109663736308306777478350192289052200586690237242711905747619696989025864151571465340432176943771836323299747781340054103225860808258082766329022056554934948515778652131697511428857766133220878475558709873349881712241595967488000402987779153926010319223845710292489909862558381737264012502329877902381812079628367867450375710590799742551712824839967105857781467013755435240199951648349586303074299272839334079306815672383501409151321216057854925533641513707824117917706080332421698593135387805966544804656899484427530957514723393460065503454566793487177298698473582191363338608672047097544943857120904987660865221432906409641400472316296972291460460187219636798814588606025049559571760087078021810916357223919147116675145274789871224696291737022806161916468788020777818208937436086201999847096221136883499679587261445454763901393929734997548135579726872257050050557670934774627001310695925674993720370641161218306447781093682059358728317597133481087123634644234071331717182972333561346067187652081635424431247854201086902553727739834216118605335643096041656218166484312954468595886831431733513664523303257010827394274987166483270975763883463392831486425620394914025465999044945032255580242720434931462475787618662162689138424020482085908833059722673824158137499751671069967584097281829527829130891661231132038749143227851218882081805906597844369005136083550351067721871791817224911546463049123360847004716875778680895372752276634693939328770594375749018875944621924278187375491241392600415256369748043504854082820435615692662321023243395733029042771206091543082130329523109965486595743836789825944480466851019353844049931885584669796295267992049441806162388583312269474639174947770966850109805726642958437885501755341881914298426765506688682144000195946963683756847554333015505458642616437218069213062047689334769278113072019006247245526731771075850357926016747778294650188861724790881248745881469968338909558887586497971522953374021095380908790682148276764152110883018165848173592967283413447128511324124400820811811030089910886621231401187852182739148944726575253253649383689545388031149042938419083454978902161731293444878026122285542788288995871832200048964355509496328985149948287130476048878426541189559398019814393325439557467464721876718128020206401617832746203196495173719458952609709099430708596280841815664573078310208973536383213643295645878921604866839154631738936049812409)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28272923431338667881396124137509269797924830329157942941924267806567077892,29856974733472189105270564448540677,33649779844097590302727,85080409535713575534448343484636207112,85080409535713575534610490663407589385,35420667275173707651083,36601258895891119216653,5397335738024768376079646152432002429725317134,23909718829193849739283,2476109802223759500190170060820,499305255254843856231798805,2505820363166608626787749042198,696982703574168056086794538922665426524184,34684040540910610683932,3773371812585659403318149388321,23909772878986988361762,32321614270791040505892,85080896432399606458278514808098428966,83086648750900355681845256565642008617,696970071039894946381681397786508253993002,696982703574187872805471228394173193689131,696982703574217583366414077520770772670508,15416493386690639906371913330038832,297431911243254763545630769,25962752079892577412450068075026482,2436488466673677744489534003251,37191554706249824999477,3763492480676610709047746140214,4129922732305083270417886910520,32026394321216353146938,165508845783011474051887919428822177851,25962752021863695313034906650318908,37486702611429177890878,470287197922664710911760448,459410703171527897864083522,2505892906980809658449489991749,25962752021863695313052498836494406,304684728561435151883966535,3773396000105323967916474636360,421300192474785470155281029759092089194249864594798642494665300044,421300192842632296295466767633631998226528071904016951124738611277,421300192842632296295243580509898420578775633230482381325146167374,421297380676519947170139254565717947173444424982939139077574137935,51428123617914089160659128295500560421967937771699367742707792,51428270737486012285989530696815166851649565170655097368516689,51427657673416229029362365492394022771821300163084473456826450,421297581396640940016664435404699448015933216457355144194321455187,421299188334685199006939977366791789178535738660348926987156756564,3451282953047354520907656593776524778947544707663965652539257960962133,421299991901775067937472500629514369130594885171533392468438161498,421299188604413393664414922937918621651505428803651384104430508123,51428123599955156684303291323702234618160111944146766846662748,51427927416580684005754475515202481621751279467670952536873055,421299188261113437500916421256682309635518549187041091688074745953,34535439789602838222946,31583672463447323908195,30108185121534821668965,36750039967126250625126,36159672105764133967977,257528946796050270118320234,421299992245054067264554558238155455457658101406777260456109578347,2476107384224474260748643506284,360275538129070279925766253,442483380261475680100227182,336094070185633119124133999,319167042423459685991585904,324003335781555780356020337,442485446314837330271344754,355439244482730615270086771,423138205676134613663029364,272040779628476411782600822,308303831273901288814712951,406213243949297436000262264,257528946796050270118647929,308303240906033340366493818,1901697158710340250883289225339,279289906697023172663089276,3451269786600415325084507493251981622918615919730545447369125769156744,1257898213499540007081870235785,1257898213499503969488221247626,3723878398533908715125376587915,3763492480381408787059264886924,3783298311641415378067088447629,30911660032861337989466484223645838,35049271596843900279592537636477071,493256788495342665231177872,493257378863210619048630417,4209126711137056274081923864723,4209143638755366494641562392725,113023031446,116242487447,105506576536,475112864947218479671548058,475123491568991181428037788,106580711581,484794898125908214825687199,489619974782594029768022177,109798791330,109799184547,51427755753132306126292592917766949208727514226601443089356964,51427755753132306126292592917766949208727514226594844677413029,51427755753132306126292592917766949208727514226594840919316646,51427755753132306126292592917766949208727514334692232192759975,51427755753132306126292592917766949208727514226594817295882408,51427755753132306126292592917766949208727514226594843066800297,51427755753132306126292592917766949208727514226594843603671210,51427755753132306126292592917766949208727809590683802602477739,51427755753132306126292592917766949208727514226594817295751340,51427755753132306126292592917766949208727514226594841456187565,51427755753132306126292592917766949208727514226594826423802030,421296175129659851786588921182346847917901842944340554807239940271,421296175203240594951415332529444243421202491430791181439381969072,421296175129659854710127435507653840786698580909297386637439178929,421300192695470814350229517837076410934138478565674594158075353266,421296175129659851786588921182346847917895796544264961000246614195,421296175129659851786588921182346847937713719276185097723935365300,421297380553893361117247319403414813899584064710435474266855479477,421298987491937620107522861365507155062186586913429257061838264502,421299790960959749602660632346553325643487848014926148459329657015,51427755753132306126292592917766949208727514226594822397270200,51427755753132306126292592917766949208727514226594817296308409,30255578934535570725050,34682797512225863112891,6277775265501627534224965901117928631015056576914795174078,6277775265501627534224965901068397731111961562823498569921,37783417951811477477571,32470161148247404026053,3451284597949457225024805048643351078811504570657498147328130920388809,2505892906980683546669371758794,2505892906980683557664488036555,4169536812676645655879899420876,19797969280834683930489893802907855,19797969280834683930549271726266577,421295371660583841110409260394650284638813406210547904805411920082,35420883269812655397076,28272842538332621298333804379379984365465207883409512660838360029920139477,295012731564574964215748822,2080038451905889861829583647234448985888984,421294366515112613972958582062760520500109695029666931819662448860,1733320387077744306186111588575,291385954105665107338074336,51427657673416229029362365492394022771821300343239458499762404,2416750342639167902335458449638,35569448322215824234728,421294367005523160037009874013699277977058648319188622796056336618,2436534410725430145565474789611,3819512132756707565,2416735833167861145145346496750,2416739461273719756116578146548,3733781919733761615448401385717,421297581494720654632259728301221902738685289955243732297124845815,51427755753127190335322271256396774878694370007641096554191096,26043881732822558899625518589286649,308312981777792936201656570,34240327906621554661628,459424427603199320989243645,421297581494720654632259728301221902738685289955135634909609498879,37192960029468036307201,286545674791597047582169347,167502525477800362327216208234809530630,28272707720497329172143402910504222371850548219455631570929277568632133896,460619628919076135833966857,2416735833167915194939288754444,2416739461273719753907621894415,2476164203885642158507327035664,2476109802223759500195002423569,28272990836142854035983048775514742887347440871939325294600515934789998866,308312391481982578569746707,231611126074022479984271182792186644081817532187422620065870080971209707002132,2436525944407211570107343935765,264782796933714012697237783,166172485670591416561271010844742588696,34978161647371867461913,2060145019929785945975989377306,2416739461273719729718365952283,28272923436276186159383562107977025338270756779078268943169313175764375837,2436488466673677744489534298398,51428123567030448913571749045362256098332249429402711529789728,28337333651061303843106,166173297343346817027320409715485776163,160190797717480926928280161294508759335,696981374102783355927101626065837685741864,19797929666752836502499743209003307,16950613574683404086865992612748328347095570732,3763492480381300689674970962221,277154422952952319775224271699651991856,250569863037254002317148130494045100337,91546622264,85080409565402373451361176314947868993,356648761246757522306832706,51427535025874435311944239356994460526639370879919792959428931,421300192695470815446757159248827150803449746031794529407132408134,277153449228916991009379161167478528328,20771544701697615231096797038844233,84416120135595684984069883924128602442,2416745504574418062178744146251,3842681951956134581177951197516,5709682307679990462751960078178052320597383502,2476148492572930182322506864975,24989077562165678022353925388540240,2387020430027524740010880670033,279289906678997778231400787,279289906678997778227239252,3451243450491802533666476793482893049542331249487560607153668817852759,309522349868830605951539545,34535493832798366832991,36306615475246240864609,82955770210,51427829339859224254331662536902614520866531309706145619679588,37783490024808610928998,658865095573719212305854200108931993082218,309522350535433726526888299,95841589612,631635859755516942798992979050554796415342,51427927392629594191921071019911570319363683086238161871214959,37783526057994817870193,2535605884888971500864774478194,2535588956090574128724740544883,2292346735076584550212145894468149568477557,26043881727984345999176293940337017,2535591377779136125314677610874,19148892559436573398894741836929403,317309547632615659758158690172641915485339541842368896,3050424501049698372588841572738,593522905270037535316515603550956085778819,31560479239759029987970100188420485,2535588958451757370159563676038,2535588952401153170626883099015,85080734113691976573800178541722212746,696981374021624002115110838920198847863186,26043881727981984815934859117730200,8533964929522696756373612802465063509227820287461816408476,183443280986085054783424260130090391965,231610794817167653731679400093424022257667383438243366431318339655911997872550,4040787420632753455921579235752,309522645611320897482627500,3451287888958547317572661370449468872680921251081072042029655403174318,380168002392596665094567311982422365111180523290696117,64283799593532407711179474263694245324730005849823305041680827,291384773442015364664269244,15543218844328314406200534782880902070005113924767064115227403039985789845047753480640,170161630486613643551373873888166386113,93546855044315599488170628833230514242443039349189,2069121502376488532258625379062502541662693,25962752079892577412450068075026918,421296978868407176573046135848550635516008024255303707416640002541,51427731245178831758965848940858420232563985772041913643735535,4107742508908419568,2436553755900015493231129434609,11419266602074200938909577917991763968499259891,421295371660634732424833414208568673624648839293065807926530578932,1897351107351103057574138483993036771729473662242667562937997585189170711392328183,231610242596568551149631612720739147916955503461248747670836341023346089433594,295011108088942715088804347,1897358344798378669474592226990682517915669942685462317673648511292653233371519487]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1344327268680645055522271187036884286697081641207131235323534505425868136282333082006820667805056214426099934752684222482188578835483770522524240430018120025316096780953109375487053535970016060615278425832991530765334263720071647081737916525106408775357922585165793156695821209044964642494080108279619648929886046706513756284448427383524124545137552796937788787379786399732798327998958036676585888484450731194013018890140075704317529940219602913695553731116131750500033022736355690537665032095813555494931708779728356676431547804645647162419211028511997711561434344793376474690784029018749724622124473653182697906167974755732187537946482588924196516015452022743555115940529502138945005885477026295769018658635298356213399052908720160627905974666735664061051840233909423021073576411340911477618529406414886815466469890733388948702263215228518462084192233942161554698473474774750704019960505587327055962486028906642016667904387424892149837867424441883943194550335681304328088891718322838581543392011518412547205902366812179075662134010417968987526323339987687708468406615898268944433135391123200982372356085613731273310479506294733337631861551577997117021732639419989469320703573811308841889926716101337709158313633391937118996091064914351595408834888010582380286134846022378352234832833606797649611901727005247879231138668299726362321730251015981352362893377211701568179574968552339604696883325941224770203830245171122152940051916804967380948533284420459286984504218395020725406117798485064747646782483987352176708069615593564514290350233665210001223057151868179919507311590294695356113496006919257924901222037389789507077825729665756927069914973679049478019182855701826150508470897990647063487329438143488285906993293685194215600289100442277144007496034495454325770058467092272675417440361141704617462408506394259402321997640626095210678324287930027842266487144014152236292355098016135195188601507691971643721089619248781657779491314174140059444738373615007985358474329535634296565601883136948428981271598807336415434212463151525230846774749630803425188636225755561735581310972922365951581371452724836498374398263632809226401573846218616279652809239599777408868843539135134119920790828684595343201200901522961178058386606326264303397177761322305354353092915242444197023039045462886761262999396130097402447967687263888462083965641723605372491938842786596998446468948371740563438808016470124227591754707965659391685657619572813310619210192179069323638751989911994448592763174927899517855724309764744018220525188925420036468201863693426483337331858736659399076416031768434247804470982083668641412668454608664345018263870569745095367294802036153688018192512303021894370011485473629585211813915017832833581276747672047551249626867761525557792473523202370162094604553949051164322219797719126016213144652684901525347123221160303459113539806496537370061011719429974063146499476624922913755202434015637553064640254617258025361708853591207557860034498792433486341460754150555477192908334613872208343738509519781702437150736260604189625190966880254051979961436346376234106883997551121835625563910871367657691174630838144599257882691168953318724239743930108043010241881320806509963546250931939995224003089532139402671374700269396173892211643808452457662631517125027221095961247702128279178574807939906627180652016552564943381064028073304687228103236938362942621627757143554336199565828373971429973128750922382988752948196945548818564404455358796637305170115937839441963085452517638966959066434796936086547977870467441469275244322175036266864755206287235736117598517536722842926028254334321936548291241885933302532046161723084945967150639717955156256272364566843114978884529101724767855986607510274269053654569770778439819962582513692921544694058826586902214978621753941396961531976267631990156353172667832735160283784794620777641932873347441493977)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [127329198869924923544941240999610856334256449316007131393509368034269225377088847450905097,1897355631142237419369917792684901513460141607527404264235041466112392816678574616,2535609513438380746313332136473,20771544757314843635087102677096988,64283799584552210409776452573111922663932567734393236651743773,213351398025643981552613971003437980226,85080896432399607344587011642351163972,231610463452445059800088420550096676197083775653679954020377606046900932745876,7847143503971472795581311260192698405868931978357143214873,85080734133499023252970383310096603931,7847143503971472795564692096726511954539956401064515705630,3451269787805790497778960956601160320726792378887847225980890593532715,10714353057837957005104114275204469433451432042944194139019256044119752990770173886176108410739532,25962752079892577412450068075027277,28272990821329496100803522583441355259031951023080331514642407980799531857,54642171318980363488133975129316707338978154204648177245592407,528258390753972899834599631831744753721329494688793443779084262256,957903259762409484529284505435342112919489532235062133,127329198869918587078728424649341695452319235120995496633023286588822307070284189985119132,1897352916602429975961674592866712102635955070606868228724259924150052885391383462,309520135791156390482877351,19489294678055174109600026964384735277053822684612886179134963367716979633473432492989,15543115097330234848871209235628084169086212545662221203462129048739016167636851465162,1393956766192807800893858451092503752317900,957903259762142675239830548497079969378471928944106451,12549966925287287764496615141921415237149041525858141840282001754843579809527480290108595820305379,170160738060645490738800827315427744741,87498573966248670007635259568329346760094789902792695392629956730117006319195983939989145587278650356,957903259762142675239830558405437167531613155604012026,8544983077828968490736214949552631092531361068535873912929710569806898356919404324748972615179263]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 19312250994242914991479965766403134176336298357201443135053683191114291258871757537973817357101063364170684423937471937756282265861789005430728999528708811881209100060032691238351497912709591315414470752719174255610936852324811197893408346703606026098975693557343753102905380230028053871264764131912943967186876092877952050837822727172071696830820624214640996384810673045364367388035186967562672471186278859820365228991297402899312402118591783241433671079879284426070423289672377167219860811271422962850553498441613227320308718125325308528713128420112182002316738753043430850872414124058053568274282920863930063974546530537493408450095961495999301049896710766106216235825014916631506867874115428387430418935508789111284386100258890547252481982747505607530151784836324510055068387052075868935425407334090702221366789010681857684532693971965395840089958428100549930670355635039562690344775029967514830415475956358440097005828193122979286680775252255256279738330370407626060951945664103602464540434276718244971075683386773805636290812747294922235280578260594510400973708766287526299032883118187986435460410786614761277526273704043213794956253693531461186673548433981896511296238300209748042144871348768901923686809001638009836981525683463004277756231009817830795220853404941835925512827495751957900598266675379979571159536117846948237391393906057469761343967299727852100574408016959848032215995487857175117774297578993868800648370048377905504654911585181603871468209898027715576794289565672919919549606132316262488400663680032996567719353128245049389237619652600024807541587822308064853624953167256156474083032904426947843604764141557783559817610838919682228216027953279422428557714695016001594694661301736663315083251659150084832759730960083521938997803698709872315282394742178856042136679852680605650703122725417404848837589842089841054175238004107231995902936810347712594409295022542498413394300182924095447703924652221370747102905430926924800784029817438279319363059045241178754214522551165193312741996180949415220177030597764703052429500575644530323942493142741108209445795919713266524502389702166834181469264533594809700872929457867983650373559233054360994399909957772589149095736604853709952205254593345731142590388324808059861490111509336392876705364341088829431795571131509836689685109489797613809075019022281522523214681261959982598525968937659998500742376730205622491739455471392054920841920830953180985282818979134795769497005017640972595181698706149538962132535445494445961292265244467346745981051380417565552751341578703098722745639896058101725445490463978576534000429941139125568399361672030460353828609554611013195024408794547230263177609860797690888969890722054680982606707110589236551605871759498358575362182943025373722769708405043806039303617381382866766835490494108056245177525149436227459181186531354229345388356751938549134970532349804776014592)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [127330048802380323257573424928143016822952943379206139981265826453802138593921847857749090,117296925749523303594671346296208813093126055566439,1143519814512750412885471949269743342473934523786566765,1897352916602429975961674592872698778896304971846226404897994868155493294217272434,4697654125516992565572589660207336805610916738176624373057319615359625966509484509232183584329060337519303800,4327492739868736612755579045935556175855486432833637418247694949784718,26527453307913839026290732841298410923112436661475171822482228595684000176104874506214973887619702952749595252790877645413600,231610463452445065425009105574549817216303109773025722148696301006210460982497,231610794817161070909858499482801700008665793065822611465507979957429920505058,14273849105749359146394141597371310345211059431,10680978267364521733160753947114687674055142747097967039391098132938416753569377127560526194253059,127330048802380326349609709829958043843231935641903938457507786194064255535082401877171580,27585275530803593029029814809533822,1125550651703290205894278855530117551902400434755345794,1742413213695646671869302773058684698205572,3451264848679765230609268360625187369670317754902608258188628534402451,1307904426855542458566752638300596196380572628597554428214584080236876441763547165388574793136,127330048802391182410506341775416985529919864023355306181911751363647315485000018833677748,2238416850724183394544560217525,304671740017608543387491766,127330048802391182410506341775416985529919864023355306181911751362438389665385389658971611,127330048802380326460037651378607064442188029438336345695427376306001155438174662265118202,70000434636201258984438142473869231465567903294260676967516336598621967647996779553268984422549855743]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1839513916597905950200621548052904824051975056754528286850943287985139380113923957152309083362738603378138876186036105251426126239448885718025646600818453161259789587979431715552793484992182703108694677003398007035860411263350642352087896947309739004902069881203577749567236932561712877440697928735911889527057388355472390493865982869854249112277478169268964196022148660929671582601538639090685918583850359281581564397414547342853175572376956600131174484239040322516591232823440745138606374520154598285659888735611302643242891514483260650439915364896555183815176660418874140350799056720499571726152055509566758177617686425095137721560224438421592644352493393041474779214388231974561776965482191735482387722855529216698732193872128253266184452187817219465190371353986027650579892132698649235194962832263332982659417928018393889107676483207678324588358772912668441558001823740628385241000742366549215655547394517814360536023185060774380975226759646579140335827078171951479832369598861408013491521986906229131560267645538019604356657336136349818132427654000083228628078986976944840870603059789076449636713227991380256609810079648668150488047248244992788361577828622977924299760765847081980749687683407529411267137186524362202078047198247558841021262432406918678339147840199594531538038806429080816862664214024522117444312150426643225811854893116391846367073414897850675902382885370964685451714952469565442271186345058458588847942653230921228113141721601526526000530370531856408602074139782955785467450022891057329616910520033895610923781649384350941143850052116465352359813057790369941165145551148488119672522728478430638764827245706640742776296134420213533101289173647402195199686467062542078992476975408706696731400133866908032475943071271345776300803510205795088854384557802459991776951142722586478180204554610682675696387017001724845181392542076083479361675426618419533075263016640536428834603963244080422189410826826631893181511707847334639063550801619602589314660181173285311545832717007378512494948092257345830632427572213982332561761031868359881573057626335357211685107302274499651031735345694600001602982804808570723728929766526819695950683254518640273446195033927580884436661855865446716785094454766472705070651789933873808672024780330433914156706275158494193871165928308666564059904120511045779585369744626245684989532705602191761903597534279664094166170428789812084567233667509130938843219603993467035010636837834189363106028687351161808753829927947455972866617949878415236557826358301826127125315509221293214081288845022206821418944290615494722008347189990175219282889365947906155338898638678231553787799814560176775601135777347196485320703723525881074905297857855977729576075089697969022031617905588013868432447838288705194140310069492932379222358184065489292879519670835637136955384398256)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37045314008291889782307,2357267558304572857436169510455,2436495720228595432264582241848,2238421686427551918456736685625,127330048817213475783769219546391597177771784519770923095994309000203741562189810425568828,421297581519261535372427065330130809289463193808217941707324825248,127329381009958575190050120868716889384912430101558517554392127672976430384964563794632370,5397357526731373475494443725714463767805501107,421297581494708679452059187686375857386695939341298767830579584699,421297581494720654632259728301221902738685289955135634887329357501,231610794817161070909171857670316790593703384306713934866550876171851586248382,231610794817167653731679421045511495033491618806269128251951709438944633855705,295012731672674566862413530,421299791059075383177907551886281341330886971429397364195086802761,1897365582024757910632691158773646009310378780651184022147443693243130654315487153,263883642161099218228120454721857396659,231610794790196187729035887090542160253030960897171479458979711870030587535288,1897352915829366939174711561311244797179080371111606577720132522821396775707254717,2069121502376488532262019579972065099390928,573439732583949143077931170223260394576001255615270062589236763305282936705201272412472097116821751046141,170159439827960015300790292100036435967]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1164326124855027368958311492073759803995064958059465439564525971148277456142617487074661918240192247640050686924780698323423657724052782503177295446195246822175908555814771985546430197246514203289212485375443490181135190447523990138645882910492149001277040718309871243664950517482911483871866544718467467700745167900918185733091658459795107195082930551711803018875324790510426192422841243391503823463631492517780798060190400900126699517700567110391345344104985905069576525407809940470933604789060173223821092921658085440948942711061741284647945248215879925304761125846987239233114004699150501575145041759746349063592816693486770859775402151362383786638550382438209119642568061281149445276678532142275322576655638265067137723372075749181838330942271989152608613520251448084579853379678669615092636089556484058893984253327931762489790732019630551379556645667118739278290060942479200654525159079121405368974588948163151414548048372745625688522372486787633218260998032152450738909990287041683529814252989414240215296400516935212909794285134986294734716140458458172135621181489051072526027967793786069013129608306083895366373322906963775841890859945216779680311852012877724108859544479182933074049518478705230911487421000454897162047472768211682986918788806381985564194929599086463158214091002209456920159543158215349388322639704054261276356885859009945878798218641169597926568875596953780825161107423709469358731722302931537895718768803749821203917852489208790518382012519508906834397847720209572236187638106327765775363936540510570143239064132558994174328175477650406041919042276141007308313626757806418082577802467088952223455946344206041078016989965682467604041447734441299475604270190458736582920000978142241613070727624566751911315279188188209204319748765125888783676629228802011689690989732587715496304369339365737245575809549981369344820366504285572900572776122162850089567211855348344575152077899143334870112667523373854144639968618804467348564885498702875181321353148119229258403222577349725679488809981281538825199848658354484739058601569191643667193158820764058531375697117979283551164738020430132364545606737558807000323273176245985622950665385644947464754280697648744389996490499470741420426211465697876800014157551429281828705907943207616389336905499156578767969370114861510945052230729692574058957354610700761061125554242080260029436411553701894083803273453851902597654651718890787795796880298033472089245853934719420357095864155622358621346755226343545710901998152874006843533748649695293624741508165915151115865051180055162488871785599331427147735146954948782789114545321776690641887720461098713991257094212925397309164039168642086945095207188649813619456098647451887117228940019214679698922761064444802102051515657411942004578029014771295952941323230420802254206755264307923289541667810838853582331054760)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [32911838036754411626530,1663775129319440673540730801295396500925870751900477738042536389894602181022489473086463091258049379192895074221091138677173978046764,15543218847946816803903005972673708108270622971094499509322852311892432515502783308173,85080409585200949090504828480282993074,28272950381411705184337982195604837598848809861744040846337798202514121191,34481334388357488274086839740342761,3451269787604653502071268865526791023711773506494813083469554553889259,297428516934256610371117548,102809328994914463947124619281833924150517396813504645347542416574769641604949734845332976798067499519]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 41226849424117574421766388684840249952298166658720673489135492529628777958773000848882642481683006848945929660065373325161288046924301749038210581288584776474926299484365131306160872935050446839969015813220293703556933604769723292324774802254269732636268699611599688455095871721466318258251612472120385054452413120261418740340324446083789320699061299593365677998716263433204909543787884290338807029239617411994556582620004295941715357565138284089912572690857879512035499031766274102792361497418268731543985489614261596466129314102587516768603071858899171377749424539050597633018739361930024507889143411395822971107727313379520972643156878871693817226435656562488381340973538362631531536531623024700016240681684979474668227456974647620654517239707362814319325599883719193101132933160945169352344223239547615313867547079055766700757697501378698274614910850690114112821096997548900869487301760947566528194967513915585558718123979510228240519075747953165617445883974182652846648265109520430805075207235261290575436795203518333495138296976953118996116205039684814168902956176927253662500091241407903724387834693089202535131112162760282415615994971015412552284283671414606845177414663180770423198930579279205910568056780051927902833206594942685460708894337197000961782794452106121170016273930526118828144372003529991587399246631164708522204124203722795331695576727733621132220737737710355200509066874237685656065742785120524319834720063260256212461596649833080069794752455311396397606045054579873236518638395643778286441128993536397510133530116381918930316586594847840223196925046520171495905658902427526910984705075150600191714803781035702008381450444818964432091401718899032268513828190290056181923120143793555911723234083868743380611927232926949533566871438450207474916744396367847471921828220369903345077610421928512566480013863582011784329053384285968548156787908584048988898700673523399135052253438894007027055154474373790257193474095156277594012638768237107477155592777492916244530984237637415134694625964475807010623767841795392818212042928243775251485126311031138456124390179738888218092506005217660180388519429924454267851753854156434005045790701264325409434059981368452135814674370992415597252010235119782903199663721398583272108986381212278688468453195994480707675854541648409128956818002566030895207367837219236902517697492868602870756984372760577219849454061609733165066591882884083415057023876995531586878861736207598494348540689180382721095121483665840382504529852439461666029912365585349289274522631388505096714771218397583913719673366765432278858527101510654262279410723053966238971597783300126985635344453742627232147746044780017599669401854306308374353146908357064520515515739452691954571008630343623607731916102543948649176747077920537659585917157146080732220460900808955755773818026740295541364831729353720)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [421296777829527120726087642835461267330155102736603268794660856427,1897365582024757910632691158773646009310378780651184022134135621772546225074053771,309522645467177110828196493,315254231846731411258270381895577091537962430212052294785945141841136837619271514448976060320316490525870444951020219,259945322155253498645160636,6228780282137381445522970502033270752124913022263361020638,593522905270057345984512122461195089158900,421298786673733920219952502509997592266836116658488363321252029194,28272586389215178844850264572680441433455694341240339144996216551138304779,421294366515112613972958582059436882573467942600616365629564691214,15543129917813473307343751939926512271800766985747775173388925495817087933848667726617,36455018197933184131867,170161630486659582732609424935191782175,6277841126977322868477475450397975886007269431681576510241,46773717464512487866581382519306392751995056825122,5709682307679990442941285587846704831793701669,1897352916602429975956853680651225899314494768694319143987998320494057711832834856,3451292824869593006640191668687132812583508411628507800398875042685746,168831266131175541692867213699493438265,229795579572496974457731107513472269010831922806857882392820157495690883670869,19960198830173565211160217058779992,28272802101705035757739398007954305520059838842183963564598344995751502683,277154422952952319775224271699652518749,15543115096421412391143773572844851482261920507183884180637441777916516499481502851949,1295946800642897005066711972699076347569008,8544917890190320151338543142726919529639110034318910328158019642770536288221547466965472743728037,102809329015285321701550201012861708033637999249969547983314221540156517824568619988426854071744275376,573439732583965441852358028160883752918419771374687209734559635964562189379956897695645360037060007633851,127329684551972986233711862778822722615123500089915003010706666921273630860118756173456316,85080896432399606901702945120019981254,20771415994624026314210533200503751,1897360153387151418542162084690519760117301610172400836825936861438591111636886475,9456463411318205576532723889528788408264500173,3451284594735090645132411011041134266606438585973537290261306738648015,421298786673733920219952502509997592266836116658488363315346449362,10705512034115008403044516337956453098408551380,573439732583965441852904470487589320660627641020096619396590234271101344045560253384248890053195319387096,5709682307679990442941285587846704831793734617,315251826902406026782497171890984447481851610507049152218840464273790316782871048526885290650080929608221270721111014,2357267558304716977023365719015,421298585732918601884605405453236072354301390402278332513964696552,634615806128251206841987725763265886415280387403490281,35126023839124121134060,5709682307679990442941285587846704831793767407,2582542965984638692446223407156014286093347939367459929142958399031443041992509628725236575076842302686156630748401411071]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2527060654240001509287560948019733371718585773878389510881930040149157335541931321692093742809412350397189345882595321559125203184746344220444640759818897597529297062437993370399060838349722945371574699660029576208715885453186982621608693768667941317180990348494154414942044852145700047684906635946150113462482451291320693490353459547269507162593574758290416576762232456559896088096470358461423294511935143869033233885138355207516323632186240242960571513910643919444689740693199388423554011500910381396876070100333809203618283664641611403000513249654524657051413157798384285992932008160810958412407044346151530168109329774168310329273417247188795404298693329871845004868546293580342378053920466304780455959756673625746701575968863984413141983492615157574791220292700635444282506620544847543327925614432383026831874481214051088293499504726686672076031263511812844562546873116473898419956658621408561049651351762669053839673532810809092361950258595548247937647628981699430719548692260173983273373818428841449920078612136218523005223445361148178234240223690610445264834511984220684530776817649520027898059996900019683535436224712942401061584848636089733120529716362492628967933993702375159017226410183969626870991355060922307790937135634723065148753304881588698761364210592559742155685970347231135229770413555541848109646381398908274530110108918892554348473854135012592702517808440991269666507397430156477782543626118940574523157957873188159067433414415122949598159579716997334034106657747876513395551178064636268533717173326675575388056385627708331198149026890822593630403018333946426051474099608034576402271356920376469856916689005865166213284849022145575454148334126176393348298743374297659946589379095394331853076489086770339559027754196923852533059295191379408377310537055794153437821547552511207557428562582987469752069360493080591423817083998846913547204346083478331367941542726975716244164682970316592218110058051018611287898293220983630781560364703297583969829226264830661679395900622206942599235421296572992116996038205008413104820385953531807363328690151761572007135881933484556533194216062241808944194085000807496185101387189225002407300025294823918720789698890675962986210286976709205413178225701937473740718109911915320986556612632662489843744007192494869369066619634922111385840520632039797089721462611977729690856190029820103699604771836148427383446582923182034037706916418405387377150344128574088414716070999613604894540006824849926448030932981095629815013420965556243460488698610151409102018238775389519065705091258927475712618525705401383035847997894553220552801269371749278285274894937252885794316659207270446910039372575536253737414701002871519631326188909697552604956702855353354096495073327574840075909600744383119896778108361867916324018200436702140432712470953133809627358306739336685771448120205013793988462034673487821984498761678852319682910587432708060279462347888454938167877453272)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [16949807818608190974743135815056456709909685296,1753127426524871890800422724665,28272761658492418145400492366560772360182269512074822441339236638239171672,10705653616839442038890063098594905224551769182,1043087759789181155609954299361258372870443734967477166431467171500124475148036746005477008675,1043080797142402737976877739421768188400928504733497311159564543476483011149539213721885156669,2535588952401153201413209138494,15543115096425939990675390847827793379554981457877429616074379889873217617636885472579,69999967356440596652881513572840724612676141554443883574220048255392960300143807884989413232200820039,297428959638095568348849482,696982703574217583366856150860193460921676,8544917890190563229506582441343124999380406310777540946948719339700896181203070021606606829430126,69999967356441093976117923359482879994924288497883627299641948827260373330768427990607673318328706426,3397344955947844975389752430927467802313044151575508980154166733120891,421296978868431115237999564096372500029088759850297676518273262973,5709682307679990442883256410527326901273306514,696982703574217521703817714821081211020693,718440597154336786878696431617554682071091834812540324,10304662541236600580203819610645926,2357267556533577324573147833767,25962752021863400093072131648693672,3451292826677398306431555728671840166467316339465986132364720015320490,2179001774795568621825156588971,4697649646301281693691271601519275174406106106239426803024964264022563236766193903654240040869441854267368925,3397344955947844975392311129234012259231980632976074244822384064079337,70000434611756827086269428161348591219293639525860928215773486431034313473812415540235752173555066360,92081383253587880589843195585917490442911191606783]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 520922514180247351441750898227075959080671627517277927019968957913896181482379939771747102698297481838587075359903896329514220262617598230792240553134460674213768743522385085340766012083917026544237771024929094094953334681868253599615454248799401960927199253206355180511463596046096524666671209195891863787773120692184453761053236792113936788397475162792758555914856415822314126616058808615955533176975636794811722597935251708305155562976738487422776713074620101132219085611060118647553717369114063696216315950704746067216583669633060571272803213044374377821769073105052029504516420896686176342184385448631594351628736037421896572263390131461927619835015534401068205296312420527132339272768296159515926963555885445750365775030509374174258849146624318790814788922221302096250801864184476280014128593804846280794367300545815576491612701951672077514805443452415157269915964870212468526394963419852892758635057874616140759625382332565607403187506260247418868659791545519660696978573161596996100601284172132576430164889616085989445279022155722249821409993755573888165591623766136016667869430180309671707095418691092061955029914745289377023363335675122553605585068833543005938789853555779096265208549159540220305541137270981091291113454663406917243734866679177415516757631937135012426083284593525854834187349931733945490491152193965626618581010769737456374241427878040944933136554337960105592587589390535896513992167531899507705935380960779847137944961407984440524820274111183388902675952076836215421442407610276435200528760888603652645936380098895035727285373252146508070396635111832898152649737668288160753759262026231521904514358722046266867804508288640708880083872285823466137141687076680797356071267169694120835830340781742569132341912656617239101812877045036833792641240025818372054836388859750405403197183629320822634316546626394610505434746949342688204055045625129942433958828297204895899941767454060988895134222112492729181455599424453578939363378439024798285259959675239494395254567983123393367612588839397841706727756331962928986727914301161591080058552241463745616399891847100572763689375690940372392729463243234310210433855708597911798521076253452419846402708298952645193609316096092446335025193696584147825647877966334376840207338011672099358818489896498238617263965061004751436666063120732000083355120583826931528942269262641909002679804775364946936088201765273364438880951998535872980383625507199461676103616359332103274843574424150561258070994774259807791388853430343784793920271274507006370831502798633654370465725289261288203290906816628029929693359606228434687655775973167714412132688717987107552222076187629493430461116272266863034047482799134569140310094930538439251976635322944037512234905609914197482439739070305211990783210780001340146075495047757464855211846871960411685747916681139448682419638331314227623205665703797949944995640332199826841464137803264653045611363029903300)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [24989077512599129068293971209987660,2476107384224474260751596365405,20447154954256206821151155791472225,2535592586705766480249178596987,170160494612300655320872160322396890749,1372176035442302501195356399261015077791358,1372178030014462924300625890233706544604803,264782501767785638741911174,309518217906306051203835527,34978918342278345533305,1897365582024757910632691158773646009310378780651184022134137245104056703552595945,302259497341767517109331946,309522645467170511610947563,102809328982691751008737111256969547296598343658291762052958167230576701886363482087912651657229805566,3733781919438559660461685909503]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 387086477075119341986281797413348657361486037560333108038120719441734276820001011107108410427794960907195956448291661558606692786041145139476796491352927746965849073452509492326916886508644462353987741801309408635285919341983859295479869588218945956458831998430775449949514497415511998373703429843115225980353992306559285376987700335161404868230477259085198720406077249990173038399626055936517449358459413098249786358229285856030331231763024921115035495935917568580777630371463082647320205187122932875327962295149399330255742925628101841312707733226496964771115076002051686131399090866269510490846476295927466110834896221144033331888420311347310686797390603570260022652857102088384718762015617966803734909318419167522906620064001949090803749100307562426123142191249841909408179912673792177970797530607623311565531669915360786607223430490602319095393733613911950599607094570756550722911653786903169614316550625087697281423244951923298661655729218018787159350383249223936818853380186868503493556737258070219448779714072983941110186121078161299765035314813574733774530721577884584580536777483024408753880557723337740467710113473682149232654853608886551013271027350158212817093947937977646986368762092743662715177952993205633574476746959133134161449252368716089172412438216857860199864807024259316654840139272189572321409978822208481806153235359934024101027540648798578861405409573490944638611371600148101066750062105917793245035643348314178340294404114471565022204737342396826845113997748434461026453894318015727759706635660472932444943661790734509138445911763368269027427174932484279180973910666252458965425819700154495856348629208619315835211713817067554414332933086081746956901128431582783083266000461280943298737870922700464727526193270178799657369500853042493339708698475233518112745328931719231512661648085083654324646559738942145792503436121004656554431817958153857540236039449388246038510777537791465500943845878458024047538875661563058915225023695298897550253293763728626679468701215506718426499013374110844745007598561824652165090552098291769684448359515898471318132868838886717821566376813431962661004617174209380030089777936920718498685039905426547413449275993265650844522477035935357124739056539444001555653115467568046465874884386323354543097918529288722128098184847468071182362636434225647292912635750037994035385582281845763563320660710580094449025350604995991499621389173484824362243699523276301031429168941955737726998964335863968912958682879306531704663645416734466023441590461934525779897785813239972814799926878600350415242996218156476570080780719610598630844901124710810122693601723579627006514346153416772983001617022397360206785829991611602669520600018840773316877696281087746177635977834541088144169309399580457741300230743779507346306411931698828949684527047651758699789321968719347291604934746616229094969472903029677825344004)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [696981374102832883207163850541287111141383,309522645683378491520428143,2228552017806835285577062623344,307102727702416443856529521,1862087914484796323682153474162,3451284597949432675160577060521993458659947286203322966272716739881078,2535592586705766480255890499703,28272990836142251483244332321327340702340968158498834802609239196750489721,168822178809387606603971444087015483515,10142403264407387126731452154554492,2476152119645536931389383813245,28272950381409494737277793269956797500109356353449583383413187772847237248,33208084954392925546626,85080734113695610434880810926968809605,85080734133492979066594167933251496075,264782796933714012697176205,3451291179163898677754566938858898468729949313564454298778773069670546,285340734711810198651152531,85080734113695610434880810926969333910,2436561009897618968197820131480,276876482852898333780486297,362693684952231313743915163,309518217906306064357271709,461828554846816746537986207,3451291176753270920036671550763593199510362379271455424914331935352994,30992789678531565876414268742543523,29856974740725743986936139279149220,24339961226686310250395827815458981,7552473297155632507414784505151695155190014097629020104872,304684728399065841694845098,2270449032992933821782380903406934020237491,2297896001934901068053290821812,691536856231969060364920366684918390991030,307098446706524521676908728,307090477604956506113714362,1881891329073827381334726355131,2466206281171444558862161225916,305895130084535885419653310,421294366515112613972958592954454717961710357603461983758416521407,421299992220591016236767623547854808010186801334141754646115821761,3892234614885201898028365326531,3763492480676610735434146162884,3050356800613450082206221510853,3050424501049698372593137068231,51428123608934622744064358853226823675824190064693003781843148,3050424501049698372587767834831,18243686561005654557808087485114705637470841044,1065681701128784267321395332142932783121537472054208731,388084079850297963568539868,696981372966780223431342817348940668381408,2832676409492885720764097702113,309521759915285021760071909,51428221658717685921879402273741565000017537706914803929753831,421299188530856600859186765993366133239924925954044556026049898729,455773889440793453876881642,51428197189672672314745047790327434918706288149385521311164652,257528946742000473762343150,3763492480676610709049088321775,6277853099598914289195769619969257783543947639974895462641,309522350535433719815776501,3723877189608053051911195863287,696975391846130435672271264922239427553529,2227012519653604516969650643044061765904634,309520579431796873013668092,3451282953449383286085315201441558605803442061611216122727076092881149,309521760167585557207361790,51428123617914088803825426382670263288033032937459053325887745,3451292825271401065506221909512107087285022328373285718903760606374149,30506011840789780536712617361975559,2357317124706043034587751721224,28272882986479340532641924728928616217673638352449149905239430301333498123,24989127097901136677734560738093324,374183153098463745821511475211967241250153042697922832,231611126141432219679491709515107290042202277641036546083822309907967117797649,19797493857452180447155474391050517,85080896432393560500852723380489988374,3763491271455481086042254518553,2386996251510862224852137552155,3050435381382074904257051633949,36749337333015270107441,309522350535497504375318840,421299992220591012946917068591483799418520728245204092841358698811,51427534974989332760370920661714682428822302465461234286471489,305895129976429699126929730,421294366515112613972958582059436882553658483677581107812743162180,308303093296051953671121221,10304702164991035805212681543067980,2535607095586705494856106387789,309522350373323924439935311,44214974365898902536844484252674918008472383727953,2387032521352242679496432888147,28272963866319342744729982467515538144917572219438999177274697333425482071,2416735833167915194939288627544,2535609513438380717724418386265,309521760131583148199029084,2476167837747515529981718931805,3050406367162404153156858980702,671437375683057604647930438034640251926948766224063353494144985444,3050387024349290319090063026533,2535609513438380717715827435878,170161873994442462489674380258166647145,3050387024349290319090063157611,308312390563162490262497646,34536394557122156013935,36306507388855183976817,23041728506159402168703226862938483,2436557382677474330519436208500,2436557382677474330521583987061,1938474340153056681988588876679491552422263,25962128096456822802563099775248760,2535592584787124941598610729338,2535592584787088910602568509819,28272707720496525457921986876735025625497998406954397395531597010536147325,2476149696628070683185024575871,302264220284781517201025408,3451291182378069038348411294241391971939027109686721636730628639992195,25962742176372263129407868882037125,6277847120231277190437543805315630433218494703822251141514,421299188138489839853408193698590710526784379986765355105427827083,6277847120231277190438873114480673890912692205703331752335,20284737157021664447071434536987024,165508358440621090247257474014368934289,2228552017807249618943145879954,2476144861367676229619079424403,2003805897119490486601946643012169627085206,272040631477986096472172954,25680714304861597837724,29856974740725743968868964479969694,51428123576009914839528345383621956861326782666278592037956000,35049241881443712377145271124765089,305893063778893483495565731,281713809660911340265548196,36158464879360094448038,36158356792969037359528,295010370201167567222090153,3451243455714449260217427594576696054443936398922445605521949187287467,74445774203715786664649797383481403821,421294367201682589267843647883568022040186196593630110560049080751,291385954159734693022902704,3723878398533872664338930379186,3451291179967661959984745680387833987381931216552803309189382637267380,213351479115658648808232851994165291446,6277862084546541799753843826447850104423704050405685602787,264782501767774641478085093,421299991999890702975915957692706473392508084592219655717397113319,3451291179163996778426019708842983072791874675716198613690346718538219,127330170300722721071103220134540302561172246524716221834518440930478006429721052839324142,15543233676573343333479610866059168167267584069042021484721576731210758562535513172464,421297581298549247663597548487427331055011533362063719703000820217,760317002409124060328124105123996577877328992383674879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3517049716415270754526215326190688238794141261886492930869044904671065281510157520471142086174663820975122623635255274530173543900361963789384823515764688626554796100853378813989232525802655540641894205738014443787952312180148862168730625345615755747848272395580380564353602443668883074593406331874544958937302072904700444210640166802390622454223733781077991540333500396292141254994455174697187460359741531316744482974452237368373823453884770614647976731115571756770993689845062354935993162161416434984583895227053796538092014150616209919949888051547197912230195517771583625257632847704150468096651441880115383911731906326137164010637341981367079739462476398017014816926283999118477692231776194715337242651616020317069304418618632443441404002278304411376664864228721842124400375020224198257210050493114781689569873985081834405685638377030791531762519085858427734854537762971975653667454139006803347771398893800559644576982792652724296150258967125898906489122862510374557214019438848191347801871158909925404408645296609975408357999328621396433859136435282237564252177910357021549868067780941404400104932341065133058426930624362974469011154303533209894676615656764446755313047918970953481916093035070071100510717615825568808446923560820690314048145927723207178880810193901720006472353927575886801752497504497508140585117790132137478729279142426553749964045927982342760360795758312010167145369335946096917168690675315727838652938187739929815354991763085915438799925824902823809045293907592983566891967145061122315243972581403076289180603317786590601095368931760540747460062903921208920532111936458586832865953893925799604012338936721235648329999280457925561355732464320089473341094477006004181919981307428323081684789090812486383842677310037425763553175271306142490836586053337310789049344572382205530542554804818755672077113873571571683305047006133517239000051724496654754467978404645350110053977869561030305485586078353350554508649093140332595622567279090656279477430063591955929027189638788235908930332975558576034867686763631247737508182913938321108802237913939091247749030927840782765869574314980588746512025426745584548447152089862852873225183598606267179361322277499348822289868978387348541417231011235591785714330392562898965270231981911433609885596499654002473254751219775320813184965277264229856118430493580106573629459264420069458071257048376610770425384615170418059203640791798953843438452815094116141295828524315423149002797878348720133573173156439973155435657703583878208155383618455738108234760283337724266413024305540425945796935204082430201656870877831603129932384402909225107684707189906094381035620735634706021528341928135855816569848472395580048420611188144103567671231938038172466648730552047859831620971419615724700113253870075634211476025783584609074735131086512089874013070340472420210303249227832779522514257256003561444066369373487978017694515220372848169195142513854215925038243323956733463649967776489793870988024379087648784961172674698122755176986920346769486260896774467093619489220541838916395823072573591324613582779914886767131261900577365280389669630334927840295596669358725530724791033475589112609785474890517634609943229742069729138342306935418189524441919264444370257347689417510476541694199016636372838896114571044780367270527627313730815169188625323975650806334809762532649863105698919997026271193514009596289987670576591386305681203193)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2436545286334863663240038787667,24501794604991983818438259325315770,51428246151702825047622275007552319426090086261449822123240329,307104349142302925967633290,205376111180557190199366586613709810579,2525695103493445145635467242388,33832128924828120125821589575052181,3644650234838800546445638773655,19797899940475415060339222150622108,309522645232906367321222046,421297380676519945341790336940249856785463183872378705183348534176,2060175245436675758910058474401,6277802215958667201816519481664934148150969432278218222499,696981374021623979145520266242244528090025,36601078573765005847467,308312391481989175639518124,1822468997524277513199124163503,4209140012420629508509377407923,124241020251881724878482384709882280823702774000567,3723878398533818590357076356025,3723878398533872664346716023739,205375867702510262222590531748359711680,2179001770811017847711100742593,421300393709845909146754205689575102087109700026588071053346909129,2238421686427551925053806455754,20122507636692574735778830236789710,308303831273901288814717905,6277853099598379049532268463507824664611481255859061173202,421299790740181606629294710674297111028301848908041399933506857946,6277865077701895075241699773991173646293797817242080422885,22828256849234562197097407394376318712341711271092109087524743263991967342423997983721,2436492093451190638171267574770,159158978869990527814892220806276302329081558030936122185888717315520770209402359905037306,289508275187801964792400871123639478218199123114489117849716376737571566038015]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 361215844413950834483092920543563928833240567713471938366338755220797440743843532955765334355270874877275428459603915925531647075487065395861647458375774964559260025087425433288263207528207801687251697416996210658068226772469630385697728818520517545120542962099774690781659355087046241141654359455379488777688758704365391655510338445565911172943256141498382638621614764907687388683160240706123353015060156058988001943958428649695207948685231332231724693712033899576441904421114707352911539515387765922514724550469086096245520245040521050306278640389326430983071876261613182814086138506524652371582918893082547113392782658144489287400879247823838851907028522139583358030452668519381298464624387736108080496484061919462133034951378911969573831158914517990019038282410583288491241140351780059292951476151904815454223606184823219747493774808403280690310793340232841427242266401784879071237439791341922126947427023245095593577441560970147451585043417538775430741147032064727495110910237807913174666526344712805463091046341154234112864995701244541842435373138164278416471468750299730133414571384726939378153454174374275501833600120964467847474395487177102041253089332567395275894321957511081352369152914719861881927364864319840978407384620189307468034850348361706125809995129911741546652028796409494411194222843720770439423785254335500048875766761793182773649394671195168492909977271042933207346667899612046860079495394067262414503329334911572764662575143656575470388848189953249872570395710645527746663619353637248249798814071920920725177930023893535497289551253326716284634015845426782935642976239412886419955585659174103898654616440391535896962528750593144537537780607570555474969140734760739791789352216827915028852872741268673691836365763804218757901227961538280086131916073305369060949299625854612904188376915824220233654759438145136441533398976913687000551950629351240637514846259408213584678559535987047514783754986017219775571824209063598755058171601739606924223421736854363535053243562002421038632202990464593965636538695445369249961922929250076975250705465456989527071140257288609640969661744882513069536159931691977030181478914771395418650799754426812929403306111283881360522845177437574781119448979957974844943272796760264270518098090725502099678947764526780594550026629223953044797817681283983092793428859352165577857675032108031648882802812885588823200172155786011011497248602515464177226730132267368955412291589688233710549534973162976065327349533571003852496692210177498326337362496900909828380229270819307043795339970176642701320798515863302626065673773658875877672415600554282064321357065800087115426297791669726583334856603440208971805172620459924748076073728279900015530632573291281854957828539491458620018557215330383322509939696395993987500150447829350048763941551765162758346915385174053304659334710753306705248778664219083673261791194796803987343900063733044131520022719524602454120448772031332661854635669588476310454397)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [231612009659331003420610214809020866538736974602439015021169868895563291601983,36602663981589582621762,924931777783629687219590047155542843048823326352026709,1350399953906351003008143738521060515818604,85080734133492976262689068728862944369,9342475986680641550608521357253290651325848339574100798622,51427535058799144197734820298287072440489941623954864894028961,421300393709845909146754205689575102087113327394342725299576679586,213351479155282402505389974711704530087,84416120135610193865369177693877611689,362693684952237913229601963,30506001937269170547213320898522284,3367464096582533135183515364525,1862084288150113378559626226863,247857539806734889492556977,2525624985795889471744608480434,37487243005998113795252,27585225980556892053241351174401205,35422018535405181611191,3451289534462810384659580569435341111050707677810788526291620447300801,3050406367162404153155515985090,51428123573016758505020088735371915781533583325848618214534340,2297888753102746234897924631749,308303831273912289031695559,2436495720228595432264582245577,1393966071681135006523692562381166726622427,308303831273912289031171293,6277865077701895075241699774001079584459720088699622829300,4017551757026241814,93547479394373179440036034406631801670819193990430,37488324131611509566758,28272977357813016075676886172151915468223338145385475601847088492662140201,307103759657210868664347948,307095495119485308169366831,307098447319113042078870833,6277853099598914289195769619969257783543947639970332060978,37634727005357800140083,51427731248171987246024009308523305619181243032187437091040565,35421856179289668889910,37783417958408547642679,37340443892473248230712,309522349994931395518704953,51427927422568456704515579138756687495176578657364581417397564,33208084958790971993407,3451278015931227928228015015751864143484898490102097487991492929039681,305895129976440694243208514,276876482798848542256016707,297430878387744801109093700,459410555597586292834479429,272041074776381591135366470,51428221658717684628414402022543946476127377963799509399416137,372357417537512892522474826,284131661318247369256578386,309522350535479910310227283,291385954105702490733391190,309522645611327484350410071,459410555597559907776638296,459410703171527889005489499,513811036672437910421024092,279289021235282238562315613,264782796915679820830977374,454574999820965605759790431,411053227052551430178745698,305891440501511969968041315,2337507670653596717376547761508,2486073775323033812326495169893,1238086335987229865071686888806,421300192769030595561376622049341427613944494561817844580617727335,3050430545678742395942117092712,3723869935610413561351290269033,3783298311641415384663353437547,2268167311384726566704895470956,2990941722028486155076035456365,9817805478959668766838805465541998,10304702164990592434862950156381551,10304702164989707639656968252468592,10304702164991478743359784409116017,33832327020622881016240913838648690,10385792185693475230774514389134707,20608176124192823071773857920724340,10385831800987052239343518724795765,421297581200370750517665845924261812969511711407755226535723183480,25070296340730316931745904729927033,10304702164991035571062886731525498,85080896432395979681468193672747462011,80427868112026271033429461185101344125,84416120006802767036113277992681090430,277154422972770233947747054236986682751,3451292826677520933013223179063711422559807209290422856857995940638080,236630168396478300087043061359214996865,299849172784728667197681026,309522350517454505678581123,421300192474692671376863596164820196289233442456796276985586167214,305886274800611404637089199,2268132247370401051651385437617,19797493857452180447151076344540599,2416744297419774144188359552440,421299991901787043117673041244360414482589073259626315697274400186,421299991607437139733874595357467476972103763707826549771660963259,2387032521352242677289356570044,2416735833167915199338140577213,372373504827760416759918015,421299992220591012946917079481184479454523739488522730744290127296,6277859094679567251859207686821429543598543001672639491523,2535607095586705494857717001668,2505862675570295097027421449672,3451243450491802533666476704263580031603556704003151365071103874837962,2535609513881102575485661982172,1881890118967272017599482244573,307102579389785553017810401,37488324114002409991654,3451258266661535945785099740748457139781411040238872415298275495030251,307103760846235939496832492,461847149182795861154803182,696982703574088819461061451322748981095920,28272909920095725226331566609835326118509734811291330566558162460008164849,2228535090779487476296339369459,28272909946426008296339800676419794770784353778339936342260759117935586805,272040926085408733606456822,10304702164991035156725125017775607,51427534974989332760370920662039200984898875979400818241318392,19797890041790804217986280237182459,2476177510334213595615309442556,34536502762275232361981,28336937351888429035007]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2146348756653020171353844756091074415319820831775847998315403941657041114805822203543208648244360020578647454072445996104577829279082763014989344490626378446330960407487445263687082945660566568982201590185191541776174692447820304736413020456630279541326180730685989856386972244326629808276052917047384359165715042781344386075831457266612841405489034142039327692917581263399959172978323016821355278610326564601093220098344639507971633828629520697953446688807757962776753743457525122702892519958440292971507777883850317380673020581832076054516975553068771930868584640272469170331615755156494547325714387172177142821652410559392884444506076638862033541630816287183114280217012472909373169341878690785336846356266141756781580559606407675961034428828930149738859759152158219167031564248464957503418252304580215337858561705732446880473238887835915139460188420593118659123049401297718514896579098293499654374848186172654493124709328361591667825946136892327125207870172370709477583068854464885128111122917906958660193916638359521160445484989709011298929990692245756022680111934866543191500941384680272464952163941344859223529981239817704353321955198201199846027841049050071585564265900703351186424311730762855629051184571178689642834889598858737973746527007375658611811322330425330363494975765974405602239814968029794438926518305158565642780664910293060839980658582389750904902407861817699697597537294520682004472965143503844304390599469341291564526038686357302617175214198308202502076994373739292807800653555186242094887248388992354786360269829053314064651982756574237275162312285488398543696172027473826887587024100069376676755412772925051245059250615210980636217407469254053222563167547163045753516643754302701407064463215363178063213194688784583577511752791576990092790072138655542562679188604860442018509654325483456858351620385613399615498802352957697051840712020591167954132895846765231893357384707472502826095236365437504567039172407342458491375434070326715938369677803070476810121121630002846806174805224994473695306722279167362437189048581686475946058015659706126649569340895663269669367675990645237834814400494876912320777238427071211454068926429453512269993759219108544905021480747944014689163772389848288559441013848491670834134713803923208076108967178270073910136795509160504113130990009819734044363430091507879339404807120994257550087987181076671145352147702408965975576361639932979895909751201104461255094336070141019056059958744579869061407085621930856800050245611926770093185846766382617435668391948450797411741088778595005536077180190548927683131002645689613406464607797644250123988217040150020514048280381824026710483482452520701817421654988472583822552262696023990633143063770320538435492967820826528675759648336051589016731544666391609582142463712136589499793987693043644863937163695930189798659246704053347151061611647998379807506450770440099841452848124200565167195905385671846675814982878586131914402050652182493385393042556728418742024211068664047627573637650351477795947291648618866422540523988012876095484040912309024364389103633207269255525627403859258861890882038635976790390609614833854680244453885379071060390238642032562828801206190562729094647967607580592539345269051060884533031114310632494891009059349840972859177532309423512680972350506836263602162561540559179617218568623286690737)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1897358345350612743614195094498575799237063419521097718072514777448092787415625220,31288920899224704036358,2535607095586795531661597355527,51427731233203286361421862957328502449454940619243143470427656,2525695110135119790055116451337,37340209683300512247307,37783489987422799670798,51428221658717685921879402273741565000017833071003784134962707,36602663981590121459221,309522645611292308568747542,309522350535486500937543192,3763492480381246611295070236185,28337441763843861032476,2505885649293406934004113485341,2535592586705766480247299550751,3733781917667456036819493727776,309522350283243135798521377,308303683645916503826181677,25962752096817538851017276697390638,1197934844983480790348695737090046016695859,4107678716832427573,51427755753127190335322271256396774879904771674872411596434998,3451243450491802533666476704241800630324693579064452733303266099867191,36601799402618561015355,32322569069099636371004,3451243450491802533666476704258134183936908531248860582688257819979327,421294366515112613972958582060766678506432321663141165389059468864,2047303560868891409645643513775436011089475,307103760629918017554525765,22433835009961551179335,37487243104964090768974,163512407106055497606972960848680136271,20771713137710893137283378075053649,291385954105731089848118868,2832519253416520878227651767894,421299188653489168836362410675503500278764158050942100217045364313,309521760077484977357631066,2535609513438380717723344645730,421299188604413393665440778995787370642885435256665075264026750567,25962128096456822802563097896201928,6277847114385270641113932132500891102353362625189394165452,85080734143406172115689785660422926031,85080896432393562271902303833058979538,421299188334673214326978788653900043038669045636463130324097216211,1862087914484796323682153574100,28272909954654937472544521317857942550943645087152644184356983870466731734,225993748123297664182642430146966761175,170161873984468820345728973860372229853,301050276284162521898823393,51427534974989332760370920661552353827350446290823504768380642,279811905220486822755186775288039223017,696982703574088823093889658419789171928812,3842681952546502449131768655597,309521760167611957567565556,309522645521213707139395317,1897366485214446991330803457443884941080659677212849226674489218401959130492677892,168166896056856636431974375341049622282,2505892906980809632061210930955,305895130102515090966097676,10385851615280202705440965206060896,127330048824612404391138134449468645944618463836030513584971110468869475158423164837801880,1307904426916339778914187997688067409516587297264865800649545575892435697029203045631270432686,460616676341022876380802994,84416120086088958432440957961305960372,7847122533249675710598567308038840587253323640849031344058,1897349297326416513363601670879195273903746284040814306186529705206878361266532288,1638884959825373139062274711900153841037275,51428270755444943870103182983296242067738370228481860508692455,27829566905975605640430794472029482642293253003698812929102395031790170103,309522350535444721643171832,2535607095438789152135241969658,1137492581448187314533916972000981616078157793202647039]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 157351967664304563004136615776249509897198089326605294077010587923088662073079101581630602084188913405075882041532437165875546415885142316987288505535153557034456465532881435774889255861504382569084292620946856358348249955285107542264166840096599477370973144976978011131873485690861167349040776109687888809345096984955567015006380526980557287786892292241818383870985001235953739039062766520823100622636897556738124343936423602316810242273405306453003082968843080889213112216736518969268601409133818778126428017422879132490137506591817692230539725565772672830717292526889116370353586585681091883051256775878533473771617105581514133070898494441023927289472603583479731503630587290148215418738454286697082075343185998568136966632754765384407610228486824390896596896103288317914356078703696992548517971790836570131101380455260789114910923425661378648013051933781927982471376769530314408630666463501938618191782665170159279160988906386810139461492103014088653679056651925004766566058674836521277243998519146014020400475355807416678489691274463687911144688350662082357877860546203453650071403514177101011492536518624565536443407198685470313173035733943587461726556222959766120476910996580633608762857329539745673441391060461848617093602056661631168954848355694746333522688925901564031075214970266292720968871400565459275551119433234466002134975943168211301664739948779995219431384822061840004966913024427627592830007783246573685825627905170674123591123930830314215545093409403004122320479333453778491288669253726004432630939984206899505915905848446388859231014142618496255756072455631635586793854171095445188965023337547201147755402370886015084880130575437437908497324443731131702034810546402450855389309471922278737681790140858336926892938128226253038412644841644347757711007019551257036846673132667964530752014475562046880114978736840452884921797770897332284504741241990576771891995366256869719168335452363271186692026010824959811896188930831996805357678251407434330989860363240012742231218070817214657965944172368051291103139520359943729713141158637906447225814296024554648209803866665146832708618589173911244929777531766941133017975739219177729505346397537758798901791237912526800645011832810250903745835711895109829558632243968023486491223145776498007056877411966540329574195204274642561040353309445999202844990429029321779149166269290230455088054507172104017542300305545419895761734668057358664354735533100477181310472934258011035832967398553188766630727811441892043792302149961778031869146943839272130091785487843513825273109078646983664233595592395286978965489070105952468039678367852947260181374957883325339099682028361855620585903887893423822744749162071223216289325563710931237848213368472672668237688111448261458051297487595828222023805182067929432923717197504216959551582966814289507776863171191586121323974422405582791634121684355315518657397238210387654351305044251140561695056064718268950759973702078337845782447298254514708765649010091130623923499566648514060501846785792682878134264160833253553571835516351839736341552360658146542762131370710)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [309522350535468915193950452,421297581200370750517665840478414714238711380120857700567151456546,257528946796050270118654314,309522350427345129734844780,162184639830051325739460424228714721645,766329988464554142361446032845263247246868214828085631,3451282950837643046596955703464009230800221189897820460912715102597506,51428221706615113885121712474546362233706143584619639430623621,2387020430027470696815352230278,2535607095586795531653274841479,1897341154259363088280617283504485071247195463010582324730939423038548103416394122,84415795567535306647334745246839353741,1897341152050750335767994421275852271817049562883195886700057084544182264717783438,5298050814461615832266041423181416863846554694839924791787724606681487,5459810494464519671034043513703534647888377561375168226674346268176785,5500250414465245630726044036334064093898833351760833572278953397465490,5338490734462341791958041945811946309857010485225590137392331735970195,5244130921127314552676707393007377602499280479746698133708469100097941,5298050814461615832266041423181416863846554768591779278670676320596374,5513730387798820950623377543877573909235651850220249371636553488675223,5351970707795917111855375453355456125193828983685005936749931827179928,8544864905370466804705059230596708016567483296592054018330621639517521172452312935384479678280089,1043074329268855811121223050609949709053710721808282200035846894947257105579000388543683178907,24832019504032173014478671274523598784962801594124372818320191252893699414008971604380,43401632272069556897923411338702166948630976852490086849007133911849808285,1897341152050750335767994421275852271817071343613134857945631743458840815215980958,24832019504032173014478671274523598784962801594124376144674983960982921655548530340256,1897341152050750335767994421275852271817071351589476487391205269286637154120970659,102809328929706930912312309733758800879615531274802818687827239761720290342211166772294538451388412327,15543018717599746750611410299091781810726385192519990507495836804889562307718023426473,56377825827973983318442,2525695102903041231291102736811,2525699939344351599937371058604,2109703727635435256167126380974,15543018717599746750611410299091781810726117534576282608275440955722739476509980045743,25962752096824622490822376517251505,3723877189608089100496201888178,19960198792695831695346800077255091,2466271563903627561578576097716,31732093114755835900341,4040782583748739252703300104631,43843344038264152980319235713887896577587847113581776662949848763880124857,51427534974989332760370920662039200984898875979180910278357434,1897341152050750335767994421275852271817071347602035928573036577890122685507056060,51427657673417325735409738831378877215374512464206614561731005,1897341152050750335767994421275852271816951534309265440217723141118276316780704191,297428959638095574791598528,3451282953448917356545193488204940924848845098858517775223033087570372,25962752060549764262578406019609031,2228560484125450226187356778953,1881890116605854540605524750794,1881890118967272017603240440268,13918333605251448611416184527311597946417300367203434133758659217415642706019431165463716660720092,10280480684698648627337163183991579501234569227564759884942603979093424735549277728705859356406250,8544864905370466804705059230596708016568022821834175191573157015732118985613311279588054625628666,355546171572793810107788585686648151643184962375628511701630050824498531185147,696981374021653717518250292483452143022589,127328955954770430899910422543072989061325328689873102364102551824938170997306895149478399]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 96742583421528238866561345710755045422046056353900087351478559585635195736668657359513429666589598939687257768658321816287831132671755954299904352043271969224313655827249235298702119255970859965479734684940337653024044687766494639826257611991338596778240359503696438863517442931148482120104354886611237568234925803059630558443295069799662692456356169367731650220536195947107674945476884723763260669398911704246669114896578884402364784370204049839935543974259641719777685657802129468121495730861674846510792234891908278382578809201723171778529473180274079913783896544541613337355380922028589196770673702163267839837628258478881407031309987047270090486256226839954561963052298768927910190843852409417752397254853132498776728480263627666127506965873106223410521324583055130687995991428008855339295974108612512948847659972748856384327367439137755705608535568460877497401800000118135751398668461839769369551967487022264784987022254348749044633243141882298184128918238724980143820090436951849455445325773386190014487597646771724285445704268051183770739222620089271937085676508977495208680137173850932227419149615808463355126750635451792252039273579789646429062078760868521789377470411709125063198251420400374965703261282010700664698904305988624089716453745084458609260158601260317343754308927265368432828814235392856752425903700123859655520128520202834943078530398118932106244670700946137780932579082265627262158658667291775484670449027396044169366463862339781941712332903292651171263363098861432939860826630479260992093287990221670965585249521112153261990001139599503233031875053105888182896039549316266612375444869364359072591617436053048497009319773216155360051660126100628104635788643418246248376561585432019087685360246278263381446058783258940951816300813255607053687850802283333944703057638529451120723008070266643355350115690349166395796953691017664511805807955038102302995287903224082856857381051622118482758991511799910722320875445155093912155681930360402526370538996047333958512772598227794419272821795216302423418086434885911458190778029713342379166492082688286049554451052596883830272122219591673531059078389575511535206793844980858064945521837593124279252895834992413534659301937247257756665398409647611981932634371377866785874361626049211408456106709733653049777802278497566728455231490286745332554362072537977301325293604136578876773105088052570229271249170003006135200043333240170807986119030600003294524514699514680845790491574480067744921468940887936746992731956583324437963848405006205068646287161860216592848088844445722010447539535772270830790927290251418816407389075260320201005520196258754262844614254712666250704215293270709333699637623339723899822400723122300417169750823100263025474836529265864033061352337590185692567512648886860860431367292512567249503950508823606486772354352081384940470271160757629743005660086231561964774722647538012190501108880355310659305505770318239390016448024027673773706265503656464206325009239440504835084204955633517946047900808503968255525851299196680325440582698664014442456045250475350146014091819734468006357379859633)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [304675872592813963555418628,30992789678531565876407684022776325,473913090099949039000695302,30830530399284500387288126004834824,301050276284162521898299915,299844891680750355571585549,4107678717906170387,257528208818152546530603550,3783299521305122723869572936224,696982703574217560394166525173456816288302,1043074329268855811121223050609949709053704739151954293982537439511089385016367671699356987959,2436487257452710224681006772798,231610794790196187729035896077681861862648393856337200563349118615320358466114,69999533304794864064143845217048232071725243005517399676138256307340360475584198468385163933515723333,1043074329268855811121223050609949709053713724099358911456735246131601006033951975159003820625,2228552017807249618943146275411,6277847113287672553043616181250758917688008731757267825236,18256308061206286343356868947587682,3451291178561296920141662462266132722737292906295217512774224678662755,692151124866246295926313808540866330171660183888512223683406859826901538090638998255742006341262535242349,309522645521220304209162862,1254941489831378006266743552733347107084298000314873892400209375021259711060947862183829779056,35126762546024131375729,309522350517430324744303218,33208012896797813879411,287751354254497071139172980,309522350517419321306493557,170161873984468820345710948464330551927,305890112173789270858412664,51428123608937181843925876342259200517930350983479623442412153,454574852247034997724983930,308303093242002159461675643,51428197156747962893714803347878361574154931816157356938932860,1257898213499882300444222698109,3169280050826692272139925959294,10385851615280202633383372511425151,10304702149267915897954249730962048,3031252380863302369931478427065868992305029491469043409222632371075063578718581377,10304702158946406058651975116927618,10142413171556249846133802480874115,8276074915343750101992632363332228,85080896432375420562882314982115390085,18760793831706747091401822032185880294537558230743493521705957787554998956281060078216,127328409334577125381008673170159876593470913497128208357212342186791305179771939315724937,1532004245303366468759401766027691897021236983257659492049525965797197556716977619465721295498,855685300840850915363855263486879473043348195474886396242363660638478388748322364323377445845167705633419,6277847119135150962439366616662870436787123040056975471244,3451287890364691666075739485159827270190968731082066414804921515553604,51428123552060286527343161491929285249202620875250899577385798,28272707720496525359806353666328275754994555739707835234367939519385613128,127328409334577125381008673170159876593470913497122752540903642999590971503693018641412938,153191099832931885530608343839519910532751220563134014783332489726668595324039974600520524,297428516934256595875509069,221259253493999756571620174,307095495623888467509523282,4468072241212076884,37488252056408374031191,1267801731894731082500184093529,19797979183146072394007623774647134,307103759981399656179086177,290170533644843099149218659,110348280337824833009084591246181799307020939506534,5709671415985387303434368606771769558005461866,3179097725453571856390997422955,51427755753127190335333160957076810884124940741067349664641901,309522350535431527503639406,309522350427358332196893552,1393964077758170193000814022217649180062577,276871759891869938404864882,6277859094679567251857878377656386085904345499791558882163,307103760846235939498668917,28272977366041744286516426809711387600255245304751047633397798802506036089,3723878398533872721526152508283,295011107998866309462504316,276868955662447781113246590,51427829312918267688957794118424252423568623290161667415389055,308310325320560923475489664,2178967920445292723934438011777,2416686261896018120990121898882,259947093583189105867469699,2456305175609279303395256873860,166173459780896683451999504693614687109,299841940598164860685464456,30911660040108546434440618560205706,2416686261896018120986900149131,276871612227832159625393036,421294366515112613972958592954454717961710357603461983759758701453,37488107835667181908883,81756933848534357692519516704634188696,2297888753102674166295080219545,299849024472060377393968027,2109677132153243812815138108317,307103759981456849305908131,2535592586410618522291388593060,3451282953449383271115519305670452740372649241306508223146273038316466,307095495623939045313000372,1881894954818214500703236731830,2228543553112470649139099874232,307103759765284067192124350,766329988464554142361446032845263542485080686781182919,2416739461273719729719708136392,3783299521305122776650426037194,309522350517465499452093387,3451269785193437188240718609811552771359432398803747966575518309331917,308310177638429583765124048,20447154954256502023191889649480658,2297888753102746234881818407891,2525624985795799393156065113045,3819448341754459095,3451274724921892588495093296922138545457406144782202734659037721703384,1043074329268855811121223050609950110910896268210141622803237620536960862661797451016632021979,289508496070610446532852689153541345473312189136479419265737386600665793344477,309522350535479910310228958,421299991999854773052950333504814633095209882241158616165876413413,231612230582627134637966177921692337480187927906589627196199741490639637230567,421299991999854773052950333504814633095211091462216223360114144233,4558181610442863595,309522350427382513131172844,290168910637725959495103470,37192959791947214533616,304677643984518454491657202,296214868243694371239965683,307103759657147082225431541,3451289534463104638778703525418651430031446046902195339767043683955703,309522350373271147880821753,11374741344233143026665970424520516869722551292,51428221706608170280484318546922297362190317734558613032580095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 869318403240267275433648627485123075999040226964398348108033550679392567402766529393753053457971732795850488636964257601778295198848697852503045266639136648399737387791223214714988668897739245274997982210911892542646145424500512332234644681505918323306411992267366370311581746330704963394852318319391339161890091771276271148083206954344636536012611807580065561420499925192431435792062602609943216345705801569158470765554452900640762826304667279925792815631337897019307798758252431334529832812716582701692395758264642234267071374588178883260852255869186132541680758850435255039051719247747313679901100861331607874859915319605138617364580130481220475560753689852757552070877011745978291748174119196112039480299657916294460729004414200133422585504726206666231284615990510304491414048193902416506811970112452031855265017150382370596483191164441253440227830960701203363780648884972346215983373768453981862450914812751417556030716897834047707970095019326761809909606538692988995352542550656925786974714283137126019361718061308760430501947717402403391705504042041739225159997136525012018978962725495798889036933344117786418896005778824659935305265958331737636420129921809596403974102582760949250070593870348147339962362111852661400443184521015834772152834627798014618269691236132741632894212537817188313098389222153427212379587379755662551953425739808924239212531204365732721193812756206772155217565962201217148567032156044053322530914227646894939941942149634825146456055610420055470682973214217828571762544582196983073349104803342051232956788401607039532967373492742383470720410354972957368157717231861663753872748431708560491557808004964856925479446605481522383470336006041006967493666082490484008773084599992079558359828778644685821042826074661859455815173140174637906690397666943333281244975890334250800008861686563794972103902880358033911149447413552752073372219159178243122760237306992998116702425606025854857484694563042258792309429458469597037380012459143941186446154103284597565961609569570370903620743285174653533866626066634734155833452750748842199311447007773808405023192346398412239504722886003029625606193355492973577656066028326752257311524102371622328598829689099298320971956458776006048945958261943555355150825403403195303007792206816461794874837645325454965729680134875996177831880613081673799367585351068367631033498529881655481516900254224934620709757120687027155372625554607954331583496696002195838870715220034356948313654456604545805241616564094914422617470548700549926076703126559637864172849751078492155189791400170243771588571886725569250277166698533246638940629564111205837999888078712566762953408798065256708358754905605972977906712072772954666270815951910107636605572759876230681981979526312499893382363682482083300746985241782837135855664994358360237082594723608334084061854079255632830225187759814027955839310635385070895150334804887472121590330889578385808422371889921717405087673028912745172107806031746941216517929295805196927063277442151044601848166985307122090910679532640291675468282110636183667005342116420630906063572989765033331378933663774980983973926847627636733423861627929617252926133561325207676483928663269215619983232814680160226476593313812603268151607188791823236478707675037713721904280246875869108489254690455239532381527776372095105440618659077447457121128582470630871381336863432780587681550703665486138397122924459199209880626830652213001812966925032)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6277859085909085567800322105836908529478505753156659885056,2436495720228649482057180984321,28272990831202523493797554542258897024431489171278071402807447278614656005,276877220794718876200481798,6277865072219792064288974469273141175569089133486064186376,3733733552221550857218802594825,309522645683385077314597899,19554303001731214255016497054397452,1307904425216074644509723140631990939271636179646849686240885751058187232362284643223234360338,2525624985795889471744608482326,6277865078067449070207762019943560594342103190986414273631,309522645521136743473460321,33832327020621847998572786104054883,11151712098885850407964861299849909941369058406,421298585929084018889119184104499134923672793636614559708225123431,211586961295182409473635434,3723878399419406447471489758315,93547479481507397633726732165158704094825992172657,2535607095438789152135241970802,2505885652245102110209297265779,2228539928253491229706305451125,1862087915222720129826064086135,301050276248127125394175096,308303831273901293109589114,37783526022810445788284,166173459780907564964967657078699668609,2495990595001978371718526416003,6277847113287672542153915501244471301762471961676431668356,37783417923224175555718,28272977351229189992052416620142294557704513407007674544445980895339787399,691536856232048340511687632346929394365576,3060294170850177880286506005641,10304662507381364878620179015971980,28272977339710657649367427381888655155310613645132778912579240847549576335,84415795537810231953065727845861962896,2505817945167323387346222494865,8544864905370466804705059230596708016568022827821948157817970470644924594914314490810135826609314,137757279540889691803220888449577798779914090853547,6899417273074967986451762719448695577033199060608890818737819171464338852649254210495057342443191676275209416,421297581200370751248461282413663945522683445739661182379591382220,1852180768130978254737147376846,2505874764828491296101365167312,15543018717599746750611410299091787798865083870957448910300780781579556523999963133147,2179031993956508213439394657500,6277865082451953982200470774554615092490952249954211902698,308310915688428879440491755,6277859087372059065203363786637961923208590300832016545009,33832327020622881016240913838126322,167502525477800362327216089487285269748,14318407026049481629844376046253218470037206262,421299188604416386819768176627095102798042831751419765642302502136,51428221631767228882211810720404446531080952566570819681268985,2525623776427347999349089088789,6277820174889493258951327170925634675233817623724926874908,2228535090779595582482363757854,34156647478486546852604745595630879,28272586346428846355795777161059573334323584041985286249132854835422868773,51427534974989332760370920661552353827350446290823504768251184,30830530401702795198710924717503794,308303831273912289031173427,25962682755250377431154673724077364,127328409334577125381008673170159876593470913586347522702026214368393655322675593287251296,421294366515112613972958582059436476855907692754443239965401003500,2278352472748967233169246993108293063906723419981496340758375268857343]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 260194327373476864198007372202760490766775167222297893661999507701172064494893770889957503539587590994160099634136872283267274027557485796118721145589220616127957016323377204923116379830787374613102907640875431534438225283116538145584040613023165015098847131016220289348054006841143690688469027274607873398752403535984829575633827151417244784467497268193321230982242368608246205377927758762684349432212764668550339653124580546552093426423623196779828097514003400963980342624058443626196636821018276705962056911246294068449302305069947760780867922006549073128342094283647669531815817025284509791103747085672812414783471447559383923226462089822599809740033768239495007625157835921412899887723885440666885325128843825094529732245710236896016857190649149081338753967325541373298511806570675337621731375212293656811644064460179136927809873871159347525139296688009092988474500303860249325833428639905249201496666356394656661327452512049678159311407730444888026388478902999818149547491254765917899431329212444935991821477078162328640446885140937300652056741049137151696928713856185548460316938497332378348978014898970864490242184857553411169330361131466933172592685866130929248075125183597499334086199857786189628726169532415753772908124066924283197365001446550325660522571479308529964034535174213047009670185477483980188789674762557702498092873112043162899394427047423182621490476860902190283326281188930256326335230504870355614281486411419333055844157344156149137891136450509313296465941574458155839607290438199813318969776054894048650548253371496103396016143117675527290216063958029581333877424835377531176268744015936708679442467923332285115977279150633584952058314041841524395584229106109969547847693951810192706635342368679671582207949855661182011636429056327165625633299639926574966475888387013388478147615801069904296891352189459660768863266200390195184486575729112769580268965065602129994078414605346135025990381951536276664079961414577311849815458285638251016412085819770947333668854265256003347544921511843147695251605216302977146904110344709717855791433430356406083940807857127408472072560683345068616200896674992011707216888251972966512620441731671805196496071503710871978479141495684327330254356095529962425355058404228896755268423768298855450104117771276549881158055991041626458868185243052624516036535493973797021749983898482262594241002997151702873094145139824503532505596950500962509226847680811427715947634676463249845861384596604278624761426181961784217614557859475712821947254885194108543265139393092038085712661349339428910961447286924829428657943486340713330631484449071980962585543947093397402224383490614314974729792648666621604565048670537691607938009764221299806270305998064807394812059032607080900579278848076586944771674648557426428406257728973578740878239211063331629689705595059133567979134495327453797082250031131549849140346755941031901235322342976655575544289324372899620784873230642111468164938713116968756682232342276448858305276414784365902211942555044674780132374711167376494739157675423650616479566405029939449931433412590324360314139622785900)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1034583358044321563549685627262955068077685,212686865038518680231740483573186868855,25962722369331634563323470496052856,766329988464554142361446032845263247246868214827955894,305894244748919932557604536,56375537992777484187329,24989077562166415892116873770612418,3451289534462810300849769132071443468888248538696774385391428491818698,20608195903425058517593001971988229,2297888752660024377121647540114,51427534974989332760370920662120330620894892593512911186704336,22433420709590749460433,85080409535713575534448354480558094290,28272963839984640349906734488068296627412135559504663490872615366911342582,20608195903425058517593006536112121,766340952135592277980213907313069398209056276329805821,93547479508706725497475573214452910109011561166847]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 887430404719192141366362981027060478324299456283325745110719334939309979624822551361159864587645976365048943309789681854865626828177197594987415704794843362961197913075392768381578000192173438966945603838898935916759550759382432318345290757450414888944701491678494054832581230164820760113226016618897244168996374002166981803608895090937556325063101892624114120643736147125132193829257728029052098262240323034786645434541366062300627333848642539527834847508158727154894935667917746573679091985624130047825630538001579619158349335480157345869118433341379103885539394976140662867215994075546599377656358284464913324593035193242622303845874912912837154553893958218888881947913548483989016913474657057449942715809322548316321433096263785062617458344511998117054813883279400060660414898579737826634370440140395441126255330118675506874354343228935285655363266370839385003092123024526020691067392511416745535414590165229981808614241176268521976934315607622870628751296329349001769290239614660137206765500759630363252772663316626704708671753014974499615860424693997457113207371492537648191652053034549854452204543265805789283530797509959952787610264386583730949918922911645119687002997981100678622019718612861395313846100337544596762526743634786671186443889269012067316832765732355149943453164905974685052301472466716899889529152687010863912533292396918960854010942198528079022841047155978728298274034473950384390588106709115651566764099630979015778625370631889899093174319315744007085464570321443383795647725654788045294041375508814955706428882549770777699182867206199821975726099584400006455348845107744465970927842412527108580488326172145865529751191064900068326986503152815216823813852459910791074749166536853572075417625265357854337874796856085748504403658351236803707972081860354537448798397832265856886999097431789785315238884790041850277840721870946941958044428397157751284606000611319733873486649287179196980195797339895491013098772876247013449337682113994935924788694480561287225040449251208426075946564994635404109174920969443746222921184441991210446035039168033692188180433020928005584383016540092284896378364111797725557048984980717489735054310102422732221156264595865098885442217230579158824035699993133010644805283581187814893192389161472943323297111378460540885724455765621973477453264951338060680289359867958722786298821223568380341572271642517319042660487421448529277447720500436590112454882963617104562688215893288203731157552856468469454194974079823926506358639534080751169654249555059624107688044405745661971066212743592525021599858886114591982352690088359523463641958694133502068077593742491669971345072463766437039758420664828224796777740948420766004157698877313450734591261755054317133912472020041841642464655518461077762533461795300644335046195127740395630156073781142347998444053004892273307079080)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3109852876785516261938224773179,309522350517454505678583869,304684728561435147316410430,34535439787401395222591,275661653156333624854231104,290170534095339424681736257,30107680711777067644994,167502525477800362327216208232658155588,646734718562208963899663259665700300762518883647451756810024925257,666480773250063436405522889856388506822311714035054715170208233546,673062791479348260574142766586617908842242657497589034623602669643,653316736791493788068283136395929702782449827109986076263419361356,127328409334577125381008673170159876593470547095737573246563341668366345895874070867163214,3031252380863302369931478427065868992305029491470260353798851471300500416749156431,370025925398352340079526175178939085974735045345342213039872115609748972025937,304684728561435151879813203,11151728446399926490721623331694037678528313433,5351970707795917111855375453355456125193828993357150471551495210448986,34978161645170424461405,2495990595001978371716375033950,231609027349945109346679006503399935524530216590486503932827531874789589399647,167502525477800362327216087286110664800,766329988464554142361446032845263247246942982961903786,187012236975508602143481660892052233523100217682819762212914759665381520356919060518975667,421300192474692671376863601612661867299305180253748181574520060090,25962752094399687247816815367076027,421300192695470815446757159248827150803449746031794529407132416188,28272586346428846355795777161059562441961527179055163047924668468867381439,28272586346428846355795777161059562441960715694467855117745331585136343232,231609027349945109346679006503399935524544841749630406695999314820723470645441,671417286922027054531987797404060558337259930044499498273378416834,645089214004887757857508290483142950257536156194362220459800672451,640152700332924139731043382935470898742587948597461480869754845380,671417286922027054531987797404060558337259930634867375022215018693,651671232234172582026128167213372352277467100247264416662031710406,127328409334577125381008673170159876593462873944521755253072341039851501329482811657763017,5298050814461615832266041423181416863846554791563731304737872041392330,28272586346428846355795777161059562441961040252640430504882742054627719371,231609027349945109346679006503399935524554811933283248663363505538122782521549,28272586346428846355795777161059562441961040371499605288934511346596460750,1531978382612868113999252166357022536987297702950281183240223523404006516072284370198519363792,279557613010805056861070126774696712114476535182349287296919935393762988832978,28272586346428846355795777161059562441960715694467856446000990084549130451,1897341152050750335767994421275852271817191146271269806338897278933390525025007828,18700085428824693057935588847597645328704983000678925102952240625741340800008246311126,15543018717599746750611410299091781810726295994996343463399074070320829251020345587928,2282725272073326789298777935497759439539182492541283589353148809892524433288771802,5500250414465245630726044036334064093898833369896934890140392114895067,22828642208924389910092976183111844912487819541359834254525988781734194269753453623517,127328409334577125381008673170159876593470913586347522702026194556516142922551755073894624,150207160414473165677676050350638985492148483167717190587057849917024732760163983810836705,19489294666291395492996620247244699884528460795385385844720665971712441149752459016419,102809328929706930912312309733758800879615531274808806460169243387346548497808971257259278295743903973,2525685431496448285460685863143,34535439787402737400040,127328409334577125381008673170159925648302767115495803564848342334986456528411901763533033,30830530399284500837718460707813610,124962604658728682860790290540601456883,28272586346428846355795777161059573334323584041990122395187135151573743862,287758586387105632583104759,421299188604392437557812655343400827432358417056750593749634431225,231609027349945109346679006503399935524557470957192180036157309827394606086394,89893234766345910418460086647940982112835218094333,37488324114019323525375,231609027349945109346679006503399935524542183780545462688431927740981714893056,231609027349945109346679006503399935524544842236576651437138218040009784441089,25962752021863400093072137554737410,696970071039894946382862043457019874261293,6277775272809314132288245469535876481645330756686442838356,30586943388243852857990029369293141,162184639830034396645680959728705976667,28272586379339740995773930601976332459165023468474679117433149942261889392,25560134954496798839619938706068196468516956124213841351361657782106859526842781317489,51428123573016759530876146604202056606995271623359762168985974,2535609512109944928430023752055,6277844120132319288464739020068212455768608454620850076025,24340129586531653062113214096357754,3050356800613450082207563692412,3451291182378363310418428244540541398207779546815172401547654041352577,51428246235517753167964522851598972432738942931798970603059590,168831915257431469141022581931340970376,2379064290318773863891188995024987778873103124436692716906627891648281165280622985,212686865038479993277221117149928274314,1897341152050750335767994421275852271817191143612164391370054760750906011571501452,25962752021863400093065534578932116,166172485670591416561270988852358986174,231612230582589278189450678839676291138352903031353529335846073166690542991860,28272977366043351469807864285147603593908570898253200161194527080832219642,309522350427393520863951355,421300193161397351816204415470416555957167698914991449903484811775]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 9125110015758587076456826301305816087737790665212831193071737689647804693126466047814808777556408689249485012272934562554919746011052643231518390390690364938646595378833033617997128711586354633879564354550296295549128349442970839702907781948997336010677030848482500677654743526145511897819927314552221133780132607258084692120514975763931247622775574428797662333554546000273249100319960300348011520565087295056769829765913930198610798867695696681962192894111899154390401694679695996636532539886287989668095913930321836723764756040131620558423997515618555985714608728068570248932771297478761723415834520361439221864476203699908668270274575991666794004469704496802361668639214607795776962224666675688042587658187028028948460301811763490294058416599368893687077968691720046012387970515099585703011308363853284155603978512527517593598938660060426967066837947821046671431208868126946591576553972180524856188119611209900522031031814897669708090313311572993029924661819425217691473003656149095317043426856283385260555197477034496089347453432574903859097583647687533215382050268259680468703369119160381538787119974133546764180217477348823578162929454274470132939966935286075771831544926627643455990898888267160664612423066654313367718241345086076281633695611237880927958598174416526943357001249518172901601299235053820404542064097276350186563116636712123469125334484537585708145308758160146296039455030299352728436823042408926151766079542659958463652060821019806901395349157610866321571116022225036305617943865386120015601752199254085354129860743695431555004497618012129604187703957680903619573249600832433855328357729167296288073762380584165374688280850519294354180524332963444237074685099247329772990687212553150357532588897267519374287325494574324725079702074350503906289010896898496763032041725687718504245028719379927502311120874830170894893696347112697564456595177763432840587594153281646545782570722169809457954102715505306210770654463151167498155883541933486194645602048200110285115158309677232670931840880124547668979278831388878707610852554041090465686387243090937143889133428818867825115131352558510457860114827456070002552998937854723293428090361888396024893512308886145030425268162652289315644919116294428098402471129872392928500498729148816112507789334375427311773055788382778376064542509267878687153475874804351891764749803740133239578141712930986745272704799177853896828032279956516333673613892436209197093737624155609381042375378455989895207191248454544420357716488160902563981452484335964562348331770931665645640651209390818947887526234857679049336166282169971232902967733634852556025296703021024927896199510303779953601909301164276257643108300592709436448239340559637898618319360375357404657127726855013684444432775132628669314137504712290986048298797267102452487127517919500831125334286576706707556508375278659825756335530997164620302566088949371402282684223143144267840932025164584191961563855262786409330774702515213081110104225277611657570032403164438704295294951940696003678485758451392042397524210329118909697394865560509908105272444406584432597636013950200949324210761925525863789158836765947674095208410750852871736082849999564351018414750797735214167238922606520460647933224590607676774244159484245970015164591681416678953056706577958952)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [51428246151695882736433544453713402867338067805164353541814785,2535592586705766480248910166530,2436557382677474330521583991299,2436561008569273250905637599748,309521760167592153471826438,421299992073462462655330076081569672658617661789445496772018747913,51427657673416229029362365492394022771821300163084476946496010,51427657673416229029362365492394022771821300163084473188399627,51427657673416229029362365492394022771821300271181864461842956,51427657673416229029362365492394022771821300163084454666353167,421298987393857904030425931138081782135749680699365746694107347472,37488107835667181779477,305885979580635437107132950,51427927410595835291500822432832101345564788160343182025341463,37783489987423336544792,309522350283216747520440857,276876482852898336198146586,280504588657459513487669787,1257893372483076767402978753052,2971207224918288568648252930589,3451291182378338802460932829825271628219094229028208798072941925808670,9980015230933755707253020429007391,1897341152050750335767994421275853002791147933466485462660226465972149304144706080,51428123608937547219209982498424685256210441241516893386750497,15543018717599746750611410299091781810726385268763842027839836439772305979816352365090,22828642208924389910092976183111844912487819541359834254506196248215463560905164110371,1043074329268855811121223050609949709053710730213121029169782901462045108593313066843150170661,51428123608934623725318927654223733816216900730589321446734374,1715311620482971861763412278313866571481929853994952199555060643124144362927205054076519496235,1306835835978718835359516444568615499086384,1043074329268855811121223050609950110910896268210052398039054129436775773614444521495966038593,231609027349945109346679006503399935524544841993157971224219322498879187991106,2934978495668051285698993126217708039919276328595796026806096812077206069799303750,421294366515112613972958582059436882573467942157786417048078007004,309522645737439278428797661,30505942512520507894598563736074974,10080231900081063307112629899038183990490565624708622535058588880744606293124238955497681316723438,421294366515112613972958582059436882553654856014426177459883096837,421299188138415009507941382438512483112130525120867708578282355556,51428270671624536590655278187265837278330373141218341403507558,10142274488417794773575698454854510,421296175129665838097295428560699810210970602882325419081355148150,2535592586705640326683054881697,28272586346428846355795777161059562441961527238479911711081765551549463458,421294366515112613972958582059436882553654856014426166464766819277,46773628239752292383868226116718351374027879922640,290413121376803450182029906619261203502946510615736938723619221004253796776932,7725222366716333231051697778493336504264407411547638096004194335968003588497960977334141314156495792541514751]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 52642253360987685835130391597203848518876949163067913650833106559475473036110383635560638740997789455968824723589807656034837799116112685802458927493458650868307823591760869480636564360624369979640976961497472977534067529693077230620925507149162788473291711809834300959809376766598322078256903811770697281297879423408663977178638877709272807943459704087969235643730990862223040950715127481605736705222680386568718004941795918265722381649411526911896014538566894572988131620894982156131695083005567351854993440002827280073488594783298147389600863325804962628932655462175950186772064785475068737931060088353462656101767067826793967305767019867868658117711565449493296793816726045591647056175400941663987570889922468215219012801885071904044412055564589972866995460268026566256196968772126919935041960531386602679664933099753843861101896539113988415200681748289333181979876871142681627079836512050469046624209589000749558437566081754625072363677413583956623079245253553629618514099771610207465235310820193552816327996097442129032188365165463464603933886520617185347555036797479602162466353512343464890025062447717382304794145155159786171084027651889177146791120091903780943120238220169452124590894822964852597330529439593053661825126784773755947701459908956434889986758994658942691474835462722742684360447852171912256965369880054161434233080114938253046990746578049336401907031496753959524847431312667785366687518609469279409844944238272542483012206352003536857545726688248630754573889190330902114695138198008048308832602196314811578591049573192052441253202242503313396987452566175930636215796114022389682626014873893263548397062890365188961556120517990356279098224929156092141629459863406780876314430585629234295749008223403241384997607954528954667495504055430922227852824257794229015006744233899146383215829088992192223986387439023854589107729178223017197964392096760860198488291694180581634564503322211861416901027347638032247751726782274305472944866827600264780172068851265779731292014103984030677638165291431463866877585033818024205899034187440973314287709808849539743250448658012679953655013999775937484538718713711595939901961981279858571797766360240550350969398179481069852458560716594630516064953942252112888008927936477317683311109527350213475073315983955490043383806985343096283060124871824579728960016398153628729336830792571336337794626653314067842397320348872238125751924749195233831207064943059242406956491413723657444925024616435238869498025628910894989590588885503255356569793254533459515123079626314525827635352554450575995676786299143420272296935711382688065310683866082280099773501276253845558606723682683864068337254992609642262246484233621292273725271636751992938511504340551068993999769974663967755831214169497066786876513437440525696067648115443394054666493479127029084644252405944228491143281330310284095733031779452836598024012281787953985610048247872963606595106716944467447853506292432141809364940329219534221077987877844112174139918055961028185278635388515972663935133413830528002070101309077377089478220062718)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2823705912990068054317701577458349345029659864888463082709925870417114060871941229,51427534974989332760370920661552353827350446290823504769334397,127329563112931522157953801892413826656099631707964843693105955738656350073566442110237829,169494663184502663223428171607262706822,2379064290318773863891188995024987778873103111142789641397764225884669946870152340,3090490886592844568573609126918366284723593896928485266856191622029288215377919132,3783299521305122719464814525598,305895129976396709213682847,51428148107911189660749933181795679628628839807660597328657570,212686865157380271538707378892490718371,421294367030043088690864095747432830411463595257142522722378857636,280503998127444381971791020,51427534974989332760370922656124583581143282839051459294936238,51427657673416229029362365492394022771821300163084449565916337,37192960009647294954675,696970071039894946382862043457019873475765,421295170793304362032252527535276202435381639227390316841174056119,127330048876487260369455789999228447228511377528252251251613536373975496786298323268844731,421294366515112613972958582059436882573467942157876489040625417404,51428123617914089160659128295500560421967937771699343851797694,6277841126977322868477475450397975886007269431657685597377,51428246235516290194456230109238135370287126731122227163872450,2446396823281625134151064534211,6277775273174689541620971199116519132870604734491423685828,51427534974989332760370920661552324116789501982348108991577287,421300192474692671376863596164820196289233451459906410604584680650,1393964075891703157171058590046510604827852,421299991999890702975915957692706473392508084592219655690016537811,442483380261466877296327892,2535592586705766442863904210133,272040779574428810957798614,15543018717599746750611410299091787798865083876403296333599651163938776429491345702103,15543018717599746750611410299091787798865083876401966781055588729774285083619206413543,309521760077504773130829032,127328409334577125381008673170159876593470913586347522706326471441660066635324364426099951,272037974930653506043428080,298638475933664552598551795,51427755753132306126292592917766949208727514226594817296841972,51428221640758752508892266963657067251709544428131029446212884,309522350283216752083877141,421296175129671826600789631598908306271005776341652898198395829526,51427534974989332760370920661552304303691405312248871411006759,421295371660622759072669580786411289936656811144427276675281337640,28272990839434265007736168876664675411652989344580161528245488162111241518,421295371660634732790788642916456199377249976147225420215778295087,51428221688655085639371579238470830245663625262733813087485234,6277859094679567251857878377656386085904381539588525964598,231610794736276294394587425071561040160513897355445068371059950759708135275984,84416119937478124540857959035077737939,15543174372020771435326392163579039508466982613242711653464923549727971511330855992831]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 54132075548547774142457533399898886877546874251288444055625438739661333362688758110441229694602668452148697937730291485458575873442830160756089210824532923068890201710880622422725004550713197480094909129452655841596464636604014582630532071480979923965057328394502980730559565491801420802985587738235853246316690586483484567165431057881851037142677103050609718048659291684571081346846808763570799507921354294936215507574254183758412953837749025485699658451239588383792181998666930043839944218854240276491344304809136968892414902116339969359760635006012214827367858772891765275709881873213770304175732450418497531587912938261093311656456169883747095881271135604897878531174245193917330375381920751464476594742866752035681733230823642929429990328391381223945479502412451317084755305305124037544934782401463454486352044821066413670059020826066164006644121047631629247195241659806054457617308238546052616454267352732094104610212694813106867124218980152571310259579407218106972043225261025182964027114693941701255559281391652683695439330344801521734491656774434542233162214213328644900678803918194717205497980691630489899783883216129846623997835974208816457653872038181795303044428577093579199674966706436125142345730406545102098996411837276764478218028193104628822729101147889864399141543013099219766221808603871391182428873525657495640943976107139997917094930429231123744029644235185913487504256548163354296061506405114365741044739208310590614772830985200325257655428826726645020972447777728109430318629815166387016898780692794361213343219753447528853043691746710145395565622911866727268858391245104319882679867359573049449511846467267446625266066340634897461933768176599414208376511588218410536507190182260993208123870134256674061963572074209347702637056063874589897003673830477519272991765438083228411299255106940126034526259244574874253664033682713417336306715763418000051209751576272396528654560942449552422945279465086979128310437177321338710359991508825899143122916234279427539439274769051424444377267167456566257119073853419734519329090595415863908623605943595344926564106697066421512613003465727894456329860948134253483948166677004886837808315236432343052594964203382639536365162881626007661944642570194924370288043954858619022768154408703341663957392614776389967560701344660186252934023811171893452732170353825673741439687752345738928390968536694165902578961699189505726666958615222360229208434811908410190313702381727246580842885908390996748984765865822023195629941250266617149887019267861243481150845795416157854069870912630533146303976938641490208475120503854696359262679624825619205441032060861127364578481736128568012649357248126362982475946892511607215877189003154345144214680786476679644758631062987000054920835840960090216828038525481322259285949666118352636766966697647696987185163569551436857442717095514641389228568420846828714072716045170405925414494355690542629936284276658454816434569483286216330533150677626997793519649953724350484447949)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [84416120086082913803342902408424963592,1897341152050750335767994421275853002791147934131261759472609092590364309260090910,15879894682247908578615962564625280323972906543,6277775265501627534224965901068398940037780959721721445939,6277859085909085556910621425800899470506729546629318983293,25962128094038380723412692691304062,85080896392775852466333774888106901122,2535592584787124941598073863812,51428000952409344194216207783208823770033381591402818496118406,6277832147510906273708033095511784287024314645106333597320,421299992220591014409890576884226160255580760438787973450407624331,82577259725464070611866664132920803250098713597622017831289076157121421612584239097420384791725850254,10714353051370083487823651968057269774513243583669185908171636803652579111160325846996968396537500,231612230515215746223208733927250614383629028629487382594781546953036052315857,1897360153718435230021661986582272895844003612620290110441462344585075072980926165,421295371660583841110409260394650284638810987621020889380187029206,51428270719527079809633693725016811333654019035131987478462173,276875449727126210991505118,3120133661437597514602043299080590389223261245631572470206265752210083193480822502,6277784257025254214681209397137464396816123327825969594087,421299992196062104827850535886501388729915771830098207667825950441,1238070616261937829774353153770,307104350277328781467860715,51428123576009914839528345383621956861326782666278568147042031,304684727750620068489150192,37192095212952838651634,2535592586705766480247299555061,51427927416580684005754475515202481621751279467670928645963510,421297581494720654632259728301221902738685289955135634882228928248,6277802215958667201816519481664934147855605343292912582394,51428172591919421648062066388158334092825458523636051236634363,51428123567030448913571749045362256098332249429402687638879996,17000250148129941156427338173127685550738563696973764103159385969316757816589465304833,28272734691963934466501778913993095638853520063026197154430951419366620932,51428074524179985673468630813531255618749679824308535867752197,51427657673417325735409738831378877215374512464206590670814982,421295170793304362032252527533282117052779349453454721724575923975,2525681805752205270285135593225,2337507670653596717378963685130,14318407026049968437385424629192519801647054603,290170532924155007509905164,3050424504739119251528302051086,23204334446100956482164211436699408,97342670735149239169443386892204871143702948905874299522945465939904643179892615654575294446823816981,102809328929706930912312309733758800879615531274802818687827294211552187846116959207104007961127468887,19489294666291395492996620247244699884528460795385385763343434713102538956513634729851,421297380333115218143881397731158599254679035538217493551683747764,2327553369994023124183250976693,3451268139688879867034676410213655233751943053903365797348928329629647,421299188138477867231905970513913849804984261539232297952006651857,3451291179766500366523437502597878770123819012740161048334602018766829,231611788816937753287766455779209800419938744563713341434229058472427719671800,1328616569487374381064449718236716048236540,1897358344798419115977615003582385838074877243995872460399411049087579041259864063]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 118814768544014495986193475528713473486338443694693126125469413009428518784515351548881577196442198516818149643587200137296030308004968438744677928582212021845530707429412774155851076490739811478654659444285258560077849440016559883872951063502875597093852159221268364901969086252124293419443469024125794474331512866902953563266961717330031783453158879757622753104745153646617300898906896006003733901071942442682759395634619108738963320150492505056329065095472194379414704787907017316830613423648875821139639712997906879129985805444398870561060360896444795434976088351873881171009967528684150926756551075535901449557766868578104946386555779977900654180645528420537651772619624557338251122015214638042626493016747666119327901831282228172174868883647156353182138871837011165874122665730443091368920692584957800059022490831270600058931072710849865838251437383552681002669564009142322274213483281760427949009553312265048505529314942714277264137606101956499131136893753779936872577844402104204204965142083554705041519699548002331443313274070567851462433360100209729448528971158708734466020326298745053906057673697030822479386173261156484464942143812491462123508289162325592727466898339949102228530779384451104521209494738308745526849025368116085776003498328509849648573898570132872625838898076421888671679197661999761872115541815907126054326083026500217687046267665533579335114028331809011779115042671712725421213312145478801264971331179436565692071322702330081761875533201995966183683917260860906923580421633934175056154803191998280052813051703358177989627674299527327416659696997150913500414836489237364188259387076834388335986701617736845387021865394595260099153995794454344374804878295806895817242195827461448707902556669212687478039980973702447337852512529489831313509111968544219715597461583983515102703700562253424137540912196498658790621954293375666888771313227699816958518665038084503683528395012942956550635710581601931867569836436151796855948072764347190361186026285193401013327779575512903961412454504256830062360088299203395456509618379812339929152113680262467469695850071032159374229970557866560399343622297406825926849826191198265441221087090954757007591592688671114618359534882464801461137176763268554130870382327849159833275693086523391760571635224916977023131326348696205302454535205271412501415938672718374500970418654145866936520966178519329981528045765670302765201892662825186988772359027258533956514389282494794108038615386738715606733372102756861469352599075510207543248773283051089696978587740709700065088250754543244479377548942409098921828797619872674899363463767941632452389724926654880284165745285738101474750912824813578945197873613895645958868115922763804502458317414771488048165532288645426972849679896546298793178352270721978685122635482408976558301120083253113574302567218860965156708175405863067905138545621867607884069278294459911926156161637150972724448146319313758500097293502717961585923094775817569480975423744469694759911567498826445025798331833698630693660)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [167502525477797944032098395521333772288,127329320205202200216847266226799171655855609693000587545326049493648539154080438146220066,37635519740046482915367,1307904425216074644509723140631990939271636179647117420431108008258358174903467484473140953140,8544864905370466804705059230596708016568022827821948158003113321671530014890951268689341269721141,6277820174889493258951327170895913232187614374417195614488,3451250039139435966601231555206542647069543159567371934213621515829540,421296175129582023901174741259589505760855894919035781252256284966,51428246151695882736433544453713402867338067805157761035452712,28272734691963934466486805464164819796965816311946476225679495411243696425,2387027685648748032800162627883,28272842528459593954424531808450012730614475894713220447594477890431107373,3451291176752682363919266579798546584113191722736440570750316898959682,51428123599955156684303291323702234618160111944146742955753797,46051902869237133392298357589816544722372202727537040358924741984922812764,3451291181373438410782427778139842857037241073570776615871987057967516,2934978495668051285698993126217708039919276328595796026794004159229774859594908062,3451291178360429652627166389101494046616610443397018315912069082530227,3451291178360429577796821011498661939325301735533233681134567095026165,8544983081807675858135674753230892279874178222047755048190474966501241913717429250920810999464447]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1770578974477217402477327672488913223723560782420137638244375289396442759717865529261629694669172071479446107029730647611786804502313387240000925685831267766657839122015950554332354870224463757462782753551890780485530570948036991907872917527296511660104543641215511149111175903010272589783872971586668237203759928888117083081296738497836935590964866150935288930625691106499651730362934061606709342740739252968627375264303883108050020091268789157659902390892568815699610014816199774838316394493714627957612266599467334880236447948076935496198923460705398691154816283579858431296568035550117158535382714417048861419972391483378601347755931437436618332366599635328638879789300644327933376046458469587359925057486553341221046761694377150443495557035747706905757754421251149502664191204508628943447525348847692477542988431967305952184015761036581967417536389334177620612712967949222502480026446524533712008839088522768726964124757590788990339299072196247684186353640032562819454681392858009399003635488324781816310421908674035347980804221070001026167934026581898261257694494087925390265280159277954885932108760314833703847249672271242049081128517644295505281213370401235678111517945202934311619522546632542570065130935729087093385090087346776671675728875613575520779978622391474324118292062060367320185515636354563694906155523822627533215929676077116986679749515115100803341038695192294170455937544826984018762567144158133842043307228272829928522827254308998917956812541034642987631266759675666546729542309595861927734808062829420936351496853367274788304027240410406389768892012048834593192225809742086223749883833564696194920698250300909097778253484166454312969524138051550911336531070021658176477113047048522597178750985700370318538317954549937740426245035723874169896268566391491508551119068372576374023570837936337287700240373785599883186671549424335062690241179901905497557881034532730678336007734060724914470377854440201062910349815497598720166518560606020308195261874095133783368821976238939828123035633682380642165392324601499937017817512280113383550645425804485857106572491451471873524375025224678746774051131156646701259329767783801850503662771558254154631660986422488860200117401365304700378693985066849580955263442498318654760447454965300715563318056957646028039545538852381677378214920481421081046588981368758417233354182199524285412468775942472785949486792687168472862970877530518494929688149149371857653457534443329140167395386058878896827152825043602710871633785488878720031354617738489711465816569348530011378155805838947038869199177984663239241411422111606538199657123180963652845579534911550649298114719725561777656908976612508942487800499407586126745231649152260163990576776978076074197656830679399780753685387175414499725619584198983764389913289383396317156041947494099749634583562525437181468539029935415619260855703082888643369014074383691454877842071938)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421300192474692671376863596164820196289233451458843448940459999752,696981374021653712682104292167166415258135,421300192670950876195901002380207756265293203423356820803145712165,421300192474692671376863596166814768568504848966850787546269762100,1043085769706700176811049834283523471616715103688571150848965941594505401154267575130769900094,2297877872327701888645745263167,2297888752659952308526050984512,2297896008576269410524477964866,1897367389840144157863580204092205321544170000218897713248071848010005430829761097,3451261558474928836816291048870470262212353310532838173358230372368975,231609027349945109346679006503400024754778800553112727116476504080934427738709,28272977357811207461129648358521576345312967083405843295908717918377951944,84217697813886016453287277832408727158405567691720439608647686696782404749655360455154727159805559502,127329866736474419974359464689674947786679196038273832635264766825105329635589250715239180,3451291176752682363919266579782207048001400436777700336978981397938958,231612230326478019807301976703901062636137711337458846745280545609252695458584,1742414546169283596416676143470514222940954,421300193136829520619131215321145495997048629740219496165461476123,217629966953473944232968989,8564466285105631924571116946296392397062849327,6277847119135150962439366616662866808681282439056410821431,6277775265501627534224965901068396521446632657250627109688,51428221703620862405640025120876562932678363384010562327561017,25962742190879372964783418978616122,2535592585820304750312342209339,30911659965154407676508663892722492,65773996991490511712650031056627366643918682506046,84416120086082913803378940003683943232,25962128094038380723412692422673217,28272802091830602343101265581530813187930204155887253505862154178392245058,3763492480381408793662777606980,51428221679669773037843303332619620497266678714328463669740358,421299992073462461558668630198627749050457180013689671339161699146,6277775265501627534224965901068396521447767564356724474699,1897355630258665582588072828413311300032313327835756207143810097673123829411758928,6277775265501627534224965901068396521446344415876674765649,4449958886924632915,10385851615280202795499763614630741,766338758946249089618397888335506750703422353742152537,1897360153387205353246845010980372057749372703004736386937698181038279859660669807,28272869506506811235513775454670389462734459196814605878928979535900984181,3451287885743567721507182269843845921958002846733753616506458905789396,295011403236850093466469333,127328409334577125381008673170159876593470548121713414495341283507932535942917539402564566,134473137432189878814663859401898616084761615451095,1897341152050750335767994421275852271817174800087963311234235712159810635814585310,3451282952243713760493226727751965983371284195540518831562673177445356,51427535037847056724958996062919046681086864655412878493631469,3451292826074624888356851477864718832293142332035948152284820488340467,421294367030043088690864095747432830371849513998262735167495816181,8544983069869003847446862973946064770808217524288872683998459675509051983662322791200823312172026,15543241087267054575654117483930189669872983234483283519222065038524102885272947278844,11240904201946077245529703892785416767932908543]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 38913612742310188026314148673470301284737646971720690676977633792326788703488455996136005989936120508806947233738374730275410067879365735476805802599679647993057442071626261120693104479440019518445556735777153384353954851301048584347200824838137453981479728797789285876196316641228914893661509814800826439940123977172903543395973599493999149315089922352430738449865094798409643604498892927011624238426577122345777400198333618581692981982626591285132775941155477150274161527127573835500566385888145984083176095526328448353288705001652341990121369619486142949883389622350279105950884373692107063735539617861878411560260069464173253624196009738266406306734145044738569533937787689706829742515906048539109480631319916129523359466896633769980854736076099228948704913600699507866397671448424122454948770858835269011466004651990917211686408192500213432084361517530010763058305086429554954844364223446527261108973440750363773549793335554135338710175818810119409129791516341407768488714209868395419680161501913487021418548823633316410436811180886153233354960690397988520331440562151044245568053609139754502461380227459376853267539035380916318292373995446188404540604177352807621815655154091233219210753537994292347467385953459505596025505729070804021795182678908539923446799293047290914746066706573453066430632613999558283450103997670262349174227111508356868330804748527541150723233508553637961283596233109187316114851333667624847450987181854647382261017916551056233446294875200172843354495953669654454432595158586810400247079419659870676659149983803272451203392456061877717081178109757334913920500246944683414040199333730829062921826211603726373261878034107434474787518615340865336612595882863505643507329911183386265668428146528803052710911768235390880818531211660421194837403638997399693871254088628868505789058723757300245614431036762715647798689328152175939716465458616679019203162773335054013489319710371663142889314152623419737464773770994421367884420840486533890557365086609092345543233980523064501824055280317406632240472141065041312453371142718034244091495145429600759434525933007953774451553865074238121887767045162160651158599018386616091429999530391630253710103144048812292674258161204814043539777349467805170049270774621292898048064642715753223268494766890419864013063811390222318590884996025896569625384799499578916493884734378639737841691646324479441051013933160140960157080344980968298907017661874010578120682474943852016086226084739660268995229329033569994377136979844292099861120674031563735596336424177104102694890374350870831925590636591870002750485831829706876693551249928515794854489959308392492953186060596658183001114624520116281423627938379622209782857957112700936570283906415855332427667350527823039653091370776051967963969678797416055615348400395767658145697602676110287075201671285676857916538313164961903573645609219916036868356204063883237401009770861028461139463828878385493564820812499959827497851282260185714337496922295723005278502338859394820921392573544262380749862210248)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [12750720895323355598297975208431378481597168327266370918519408775428122907028798168235731689161771,51427534974989332760370920661552314213269188780161022932501817,51427535025879185370676973556456071556932650753805059907405114,421294366932002286556585767374488138194392274975765673248032048443,421300192818097398574772535373911453820021224504896513967654356284,232139881090439204602037565,28272761658493222448163055644386843336728114241641460145867102486034400574,3451264850890114252989215083639606325306217198092513837784320959595839,3451264850890285943379279253465190837002943624548621838068840981087552,421299991901805002048632902850359287452417371901271230364800795969,421299991901775063187592179304079884968619178843613578586657932611,51427535025877723869039642653537867872099934470785403974862149,6277847113287672542153915501214749858716232672565827749190,51427535025874435311944239356994460525429707064373231419147591,51427534974989332760370920662201460259309499707626832186852680,28272748160416525791514928102837946262802381035778767899854800417526564169,51428221643751907862145956140138184067669445849137074784191818,421299992220546115616618263253836582220457264408223435679901959499,3451264848680083995668079172015104258895377814403812426034767235138892,421296376095016046478579703285304236325928055173519020317992043853,307095494705136548119102798,3451287890364323768370343468201475747763951836699619240286755039790415,3451281305333085650560568081683566595222252026028059596758418384504144,3451261558474928785932650043557754262032862175891654380631912130823506,3451291178561296920136546269882397487815902028618849148115618111079764,37487243005999187543381,421295572625993916983441932304258065744626794072022128921574393174,3451243450491851576518401490621855775482203767567418739249940964590935,51428221631771978940944544919622579493894073937017395729417560,28272963859737324392806602548485994185360848669450992744321819023462647129,421299991901775067937472500629514369130594885171533392468438697306,231612230515189411521574079353008842672793257080228961633430413729620575405403,421299992196014209226095296105236891487005791172836019529808364893,421296978770342429561495696722289521505683212079811674246915310942,421294367250806256386989455250671537039717629382827240909941523807,421296777829527120726087642835461267330150265262347219243267016032,51427731233202190235193864780139849685828927577292522824942945,127328409542104593243098580307544879858944346514210409086134855725483647767291677382198626,28272842526813285756357878209678349135234055050398209775730893598340957540,51428221703615014927219739669761114815728398334244071744488805,51428221631774901944219206725458986863559506503056707594503526,421299992073414566687575006102020588416823472841478399583086462311,28272869486759952269467554889516813802189270552531599471289696245196801384,28272680767133282852581967931552415092851379900573533880838166712484644201,51428270671624536590655278187265896707914739576729960319305066,3451281305333208360964105517613293673871064740051708870825888238191979,421295974360504989769448234523512178545164171444567308190916822381,421299992220591012946917068591483799418518308622587265927622182255,127329684455594159819063174257693747311405628047915284686265302333211584543321032833385843,285340734711847585269073268,11240599273716798338982554852473597286208161141,231611125979654437318406802480124594863695796411095299058060024416653951649146,421295974385036895064826228241406449550115853440661883512782341499,51428221631767228882211810720404446523825626671292015038449020,85080896392741996492780444898810447230,421296978598670004275630354005213361852937151090646083714023703951,3451243451295369638505204336852639836211832789253057205434365590160790,28272586379339740995773930601842478980002167958431462842984911611681326487,51427608633550882526668467381593586400152179175669544640759192,51428197111838575027990076986608534058653856163090643526043033,3451291182378338757563602531019933981001896167983994434242694205588890,127330170122817216030461534469516050377595835883569276324375209239782228596159003063272869,278652987704612053211892909308976854112068128074055880673033029289641975268780,2282725275276181939911826713059138388886067553025715909243851989801597937441326591]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 7186929219973820286918415674512648820074406318000485812034963222643226430488093938004956356490536052501803980755740892562077493329085984174225408788233935157575902276581078985108198176873109129585080209066026704472477289188115852476387705781493705227807701624457151264999560260157697032235407501256475220652728830036187740760262191388568517848414786103349774056977134830330369536789883209035070451719727611984974948522453150230280830452814955718186670183604790286745088197430718923334781477656851952392270172049700607326125590840604870902625044963779491628074077599533892482650242867389910893377579189677220672303497711894787407812541951033260009964137119796002916027404593036232638644003695628177958212304187832059911840555368521016376202008172622468514792975031155856323366543373323708479497326506711460967755395854870646332002656137731576047170284970999803397458359085495083396348347807494580889657152413976975157289163073583232566983786208242708976745088015907234901469712237577368098611383510001241811832158001890887813277681723485611951490269797864410033021569852276049006963217305404338908101198403435416140633053702979816852943472817807129407279753454268026838274300335559299056777463752068269616894052618679916994318748437137383458799589970304364428776911929752906627642361978461275022532171760089514864454434561178897192609266824248124783958860859865899412348406623406718244151530511019268642757940250999487717105162823340511462827677404429628211748285159995022480441977250177479916912032511529494027980452469950842092249137204059903486251882234190096346280925907495364459020096287576213057171875279352473579045801980409712884067052510323051697732147659738658870468956981115699901851835726495021363259701493233260910603585074994672864875878002522960979399837249134777052338294327006176739412194270437213325745431069097106802179894197426880589692923211412979493776676252112616052671882767355260597920655930555633860642063436011744732528445703659083746243200170281060933592669561020295858070064596762958065675773199513833272958487899059673071931040269549125544900850527453081081043795284785018539850346676027662058410685203422870509847262188589300746067339629784661580984516485026215109351515609612444745383115719433707720798267194657847506351042611630005975645788830421210451298959610617593136277869664825421712920670572284257975796671167471242087850053643057219015539090733693397078778652091047186197655649008888364160568701200846769645083695791130905267559732223638572340777209925217323547750974283198283431247412604039757240060413315177177810832747927003722835436693927056553656800766957734427845306386138973357376992079370817894465219946335551364306593057950063177462634467188758142465518775740129196256818313880137115372652380062885654147595450587091603647696495733126634841368554881172773608555791326250704408643034948639936557055807082535267690351709686168696548438345866150121981057719073906393180471544016380682015267782874675000402093827925525839153919262723876387884149509939029293173810712745779680250832)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2379064290318773863891188995024987778873103124436692598094607856092011652095166028,28272734687026617031199056272346892388043598260457842916271016637308880482,212686865038479994162790933477553129068,51428221631774901944219206725458986863559506503056707594503819,6277862079064438810599797906947436873454353980101393401566,51427608633550882526668467381350108338717682373607938701313759,1393966071681135007733208767897942121793250,11062411096161989970016210907707303511939532516,3723878399419406489255348455141,51428221688650701134459586529716219191165476413674845289858790,3451251685447584930539798653838595158775367569852361083665291410687719,421295371758738392282719496955001821058267017439373963894457648872,766329988464554142361446032845263247247046337054918377,51427534974989332760370920661552304303691405348277668430202602,28272977357811207461129648358521576345312967083402207515249833352495384319,1897367392380431659184734858059847708023224945436515946199580043333348187673216827,299836922687389677881706301,231611567637446430903092017113636618489794805802596602560058693914365486712638,231612230515189411521574079353008753420803826347181408676644349840205248612307,10304583298561663656052465455253469,1694941260719627000900727821429772789871415174443645242704463907831021576589145743818098722791,11062193312128553353835760962844882772912293865,1897367392380431659184734858059847708023224945436434816561165436651647999278991357,11285527435851042252165149099924111924161136639]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1517915797591621821639725754756461154587167386045716403410506668866461839851262355941808564257106463079105097737340009806380869490356646575680740661849575842466941879134144662316616078490448373580608001445685317579702719775450450431619481648602865134005192250642790909591383117683498566119121204257303060170837241972513276972501297660158195519406109566698153161643558669095031562462033220198172625331519699559774966225795643933122095249458932446692433422136065361067061415285635448466393780802659469802240814049679568887316768095490133530441494018404316106459015998202209743662765957612008388409616546184808341879059360711364077095789082225019086578030344775373076495349384815101656090329250614088096739622111335959551785885693179293628595973962232663255318188948881322958453116511407173674810407796246869928512675876516702234568536748947365675458910677913880456112386843835342601291776860988972623108698202610203796057676928329690403460444552439229005958529520105247207470035142497333633511447984109230809361192588670569350283511687111820943281638143764197123119486105076445006703044477951732295922964916571973916092758290689549011686181492673127159999397713540164894341944417273986928446033459554025091189538548617184832917182237836577439427915212024877214585705871998565318499541652210715179735198529068371396864656626151199734534301696988672608712695421072871277270643518001001497124692558894789056120200362919982961801827154862963612570981129050625588171137608388406537965947872942613564661735910381385572699563393790524694544613014793092632900609728114166840378745353512326405202803991624797315268527001908600950701597165560626077747460771909153832349960280179570999390984247301856245981982835674825173826394375182257671767298567619282408428220165779950609062828999291696136379696918327276311667693855783769417261882899653836590487954169437430293839093467556934830180278591716163089105216410274502748754692530392042473069972057232291225378563548793417981640547919556452971582035878705070239714709991553773080579028401917578400386612099430703259706446082448994155198865786807044686369827872033310694732669627094044114588821318251967372243042379138484002541186763238529537670758887530191023343326698919548211346891449084018257949506248166742574705754198455926988926532746116954306175016582989077054589418640132905927964308547731010044597278290265996490482189678405948944400724624628405872820549340799118110435845243507026362660594850946689348055283128006086252023226049048346507326179161654008790504009703260191004501121611157233853574468781151682203958199081821245221938369603138114226400856647234347415505355045094928578069530184120381011542222826059637315507358663261480680402292377111145946281117426702180372728075584332704819555891387339077630139702008462759996341893925483366599837422523490735223244846677227816226197745090894007919136107014628604712625)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3451291181373438410782427778139840862464961802172383164800251003684990,421298987271159477134156939693250940417281558921154378715589003391,231609027349945109346679006503399935524558801483569175419509776862148878944387,421298987271159477134156939693250940417281559659024141663971068241,3451281303725338436683013649967111703898370464190438721870551973874039,35450820518420060950701589122304769835492794051531296081310618527854774689,35450820518420060950701589122304769835492794051531295786036594965406665128,421294366515112613972958582059436558035101190797748310517310507435,3451287885743567721507182269843841933300390466461262357115285491632557,35450820518420060950701589122304769835492794051531295786036594965406960117,151851057454832881482100381514655108155658683439286135235978325286268694804727265598690310421003986893383970584468970842031215407524548332031]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 419359799669903585973001022238847735852767727607449741818144893823104468078611486521048012771677539565600828413066791810665352544608374355935675754080005806838169005426228136845717947619743515994426569262238800887661785166930774460179798032911485431245990832479000607774233831548888628573669672134947563739738619989028367788537590931350735629217720372599786922162467490287166544656704977292004895019406341904283864715004062358718318861001655444182807178372765845507104741611904807697149186678849867601957686759271656196594178272256316559254086207259568165197819269200382505937320694885625402260025484264144780337985502851964461856026920928758804276542622827630826720003376270775025896359481249835010229393593092454374061002618933001719443957865304709714657334388781319684760843103092167859899303945846339895548312210107018059870953492806324150193751652993272334155754187567402455174504468005190754865110712762015486377154026840092079914793848993148498772685074874985424396299706898116968312144503063224453344589990874726054007561684362230621782965984654355063226198547644768393003833591403219310497606216760404395684747594648612019130160114007648996054903710153727290252784851844080907095390763508228744951369662989275650149158216901156611328349671116457466091240423210419429847419004148685087149072286006179010507712586154662706190008132998841837906367362718060439939555029800418094218798345446738011524132792761623485749230987061710358422656031534650660401719243410792643317072583074454858207509483821208958051417916991645796307876465056837385113907031551590650897123213713298472180396847277099012634339083710303502522018646702103064184000245095418739828558079314119265406698085164706738392772131851821498083508391361407202117507485857210146318854878446911542096099584041980146720133226726851998627891598031595089564293619554955700838616719826525505840479562605356913576400560501876740000507222731419729921396304022368296784450044934222683190964268206209888512225397341731952232689390131788630561645712879756709352640270222684754030866401538026552642585062916646229959659859893049680845425291035517611818633713898738005735702083796808802088690753980689715935558760200032584290597287306078460263775344840251769778292054027747750597200103360944270306063329065927285552329929555175011528074206447128083779846712920636318663505313127633959975235779937255757834127782847181021363430308633796787028035516394503534129311113500187147697349046858854734140400748656388177391892644321676160042908527091218088449058187461423856849213092866069766609259595438293199609924435761425140227120947685712077646209892554846102681845892038434194018482416633087464628773506827097101216821479486998174696438709248520943330812866124245836825545041404714394597980386740274474)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [6277775265501627534224965901068396521446704732438193785586,51428221631767228882211811385180733414555822689836412934834931,421294366515112613972958592954454717912186706679969551273870772980,51427755753122805651998869782664734589947786548295301537909511,51427534974989332760370920661552304303700112247518053793024785,51427534974989332760370920661552304303700113112209182248160044,28272640320629857728469010530501921681410959170028961928226261840193407789,766329988464554142361446032845263542485080683559799792,6277784257025254214681209397137464396816123330029556255729,51428197111838575027990076986608534057444191969474837669661683,295011698492808666714131444,10214813998564239301918159680348822896628255735,6277775265501627534224965901068396521447695548547350318073,51427534974989332760370921991510585682639977617643284189891578,6277775265501627534224965901068396521446686700446155754491,6277775265501627534224965901117928630867392532515055225852,51427535040840212078212685239400193212444445293811138506804221,51427535067778610257495887827730512049070973912109287138937854,51427535049819678137973752768843632824653288166577188050848767]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 55173359840678673429054250680351519736236230550262228612729061433653235918733667739497787920221409402182647459336528503422879867857351923645572716374647380108564992615507014656134580602277599973922468365224701367832624271311068991350204907648055780719998407916447283370087394891843226212432401955383830440470047912810432015140871734589133612173842134351994757617234955613745179279371905870006076377658831424541198937794728369038759650408665229120590767860693819235652552661709083912756066618920640900981352985720070782015007453326005194333093927181441131035845896665540631594916227272694786925424139548354404234378476809927481561808328387456502510180294686446831262121795376053822869642432315342917534506495569155760955844867509064860400671462617156497593884883442898682659454304727818873854933983293306166848175147499856782992081624752133428929361919382133928016489427112608902400135741950624789097340601806764555191328205498801431210543317658362517155294773197342494288458509176519333886300919973577710938758177335185170899629241451268342761393354645647779529160948388042607358890764620810788013052548648243668899854536264188456540840732565530660140483908646811250747368215222471004198108676403030303457678398595942801549672147621803220254424390609867223800367294311923422311153283332765345854798149947463399963197396574789666436758784166631744860165145456217867820530534644336340943570234114234206572408522803582386900486990132166659295299883727852260004568875394406807212917288785717142536627863222285306091764594400702093708770159008541956039054689053680064037654058567655436804840962508005011828159073161315893306008954718332263739115541192028125784070141201026609193260385515816163466254568607462442000794619721072675262825669676774624970013436542799277758357056482480874199871340813816356116182025279456826329561468267781625088544642319296037518369872688592812595490550885890693490495575255083007743694404855046444713273904774972513020799499923773141376936502616677209277095065729402110429577482726209897464241065396534930102253231930448390327209876713947332393239050758662413225760194381887909498705302642461881157422011884324704483074823864617028074234606291988592734048394209012313934405737265988221759189617791934344428755866878523139231937551834019752028908503971316818256736756584596838027892883199570219285686709211197306476988097193459673093038864904740030315928374826461006277132294187808782023272261077346967605545484988223653977077091630769609015751591419337630213830498820659100438861037869015720780328395421492486585910389288028849582165688594718385567348427227066958253838074092156320142852913488665404711143282786105872604488258744295803962223463463606602938684370914660205806402895361507532016219754507382344881997182498182269978560225518522995396937471543182862334786015441631145410196324933756553622592481686705534614714315774256)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [259946060457370807347825692,6277775265501627534224966144546465211270464999313764535430,6277844120132319288464739020068212455768608434808165780825,6277775265501627534224966063416819541337887892778721234266,766329988464554142361446032845263247246868214828518751,766329988464554142361446032845263247247017749752597964,51427534974989332760370921991510585682639978914827312773221867,15543018717599746750611410299091781810726429881145937830362131394089731553076733332991]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 234712885188213001538148075111541650328307145344670307006053395205776487672451222045861680929435845977462471695313015174202685941405662918820206094262212427829428224277437328938207389567261635951553594215279280664978792944537682434510438820412940832873242755997633561009287936480223949842497506391863541441089212312090617997531994943847563680329265946791931254705713401054217882422233291750722300077272882561012570299870528719971485982169914013564632652179326513207588763817636786987110518775510402413242194421010037155890051338709525360114577268265162996800069921418422748634500399646492474573752969598427320799238646093448412455953781719690359823733491545684376360934467826266816333863940815462213217782800677830337365819416442056844094677460307723764876807858197435751074365740926147760069743398063736031804858953679113585558240409452062167715694151419079960435601160885174732740921558074716654740010576376170313872806839540573268628108071581024574274493341415098893115798875794769415628970614348081035076573921222128046329018074279867249621267868306678903295210268697155151402186628361877557932481187359317884552163606246857719556170111323823476821102855350748409728650133399087793682832538034775023051447292108222780222847273857139693397464303208162540330135062482954873212473940149835940628523807747375927583095347520599480432853491429036193862674944304906140136301236225579113916358165294827452879267715161045501910608989997202721485657173084711125034510343567784748770115863443543837100477276790394498797467400920079809879014307265279797008812164803369141527795585987146185532484340255735206903482332830516438372011061585315153357958672610230395939701951049911793151222561832313867360550354701646218567585057896490061913395874936775889304891658199592705175273823726414734625249879420984863009185393976205790328129706877237581492918522065781946294261798088630412005002080330068913466888933669826184315280593291931264305359584798979090803711526421357538217791564006794661181788487369858872344803997739465413592093959675237338461186761296801818443015050108681678716060788407099832407779633482161121743439931021044217834247147522422199025663211673728274983032683317686980610706777493199732387027408096855810628930338209333429081248971069319807845844445249113228040522237901874929665909185277049963149818985451165656159579391668618351895163616323094962498228840642067235220693241485908105959942669553275415651690255309023336307454054163367442971393023626730011920800967778023621218286300012067699928298298639578370618597909046423562035756510474693683372884839697093546281711093420293348062825582116620892879478242955281950840849336493810487446328316860328923606842067018531962369944449229720758310013799656415930510554288342651533572242511540827905334119515742543708918940848747782761042361914792899907884179826761360890283120941450316766383649861381360484808141890819491447066237533171393725745078859718316373720584203038260633324299101173727857417473348213204726521311058096249589018312561671268601923272252243354865818295674657238)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93546141169989519331231205181306548736189967650360]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 57 s31 19968 (Replay.Compact.unpack 57 19968 3256275747886011126976932856921738047923741536727195337072855005752729999769724428090766886797516830507795932614064247347362386878399483559466811288085986991772641396835691361247739883019687843826921709529569301739856505400585140381143010342735637366535746218947017136805815924704747817255463104814792)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089291236088764750488457790498704695577882108556176619774293384770879488 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20024
  rw [show get s32 20024 = 115792089291236088764750488457790498704695577882108556176619774293384770879488 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have bit10 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089291236088764750488457790498704695577882108556176619774293384770879488 : Nat).testBit i → i=40 ∨ i=45 ∨ i=152 ∨ i=157 ∨ i=169 ∨ i=178 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=225 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089291236088764750488457790498704695577882108556176619774293384770879488 : Nat) < 2^k := lt_of_lt_of_le (show (115792089291236088764750488457790498704695577882108556176619774293384770879488 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089291236088764750488457790498704695577882108556176619774293384770879488 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=152 ∨ i.val=157 ∨ i.val=169 ∨ i.val=178 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=225 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
