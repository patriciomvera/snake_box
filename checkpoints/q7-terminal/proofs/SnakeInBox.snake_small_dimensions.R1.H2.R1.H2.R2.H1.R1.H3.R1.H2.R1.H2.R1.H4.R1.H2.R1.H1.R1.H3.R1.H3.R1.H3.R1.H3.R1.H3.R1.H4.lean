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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 1275158531)))) (.fork (.fork (.fork (leaf 2348900355) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 95118293049477))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (.fork (leaf 25840603766799) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 44532435656717))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 88520417992841)))))) (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 114910844690577)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243))))) (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 29139004465157)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 1253401) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84122774184073) (leaf 101715094462613)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88520954929289) (leaf 101715631349911)) (.fork (leaf 119307817394327) (leaf 119307280507017))) (.fork (.fork (leaf 119309428007063) (leaf 119307817394313)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590957988797898440714) (.fork (leaf 102815008792731) (leaf 120407194837147)))))) (.fork (.fork (.fork (.fork (leaf 102814874558611) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 1286173)) (.fork (leaf 51129237020685) (.fork (leaf 85837127663781805736230924) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121506840682637)) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414157133615890572) (leaf 1302559)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52229017165839) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104910) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 88521357631641)) (.fork (leaf 123705863954589) (.fork (leaf 123705863954585) (leaf 123705863954577)))))) (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 100616656707747) (.fork (leaf 127004935774371) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 97318121824393) (leaf 128105521160359))))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 97318121808009)) (.fork (leaf 128104984289445) (leaf 101716705222793))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019))) (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 26941055131685) (.fork (leaf 59926672416811) (leaf 24741897609229)))))) (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 33538393350181) (leaf 59926672416805))) (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 97318390243469) (leaf 130304007577741))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709974640019669132) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416622097)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 62126769446929)) (.fork (leaf 97318524526761) (.fork (leaf 132503030849709) (leaf 97318524493969))))) (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030800529) (leaf 8855301943827497320592)) (.fork (leaf 63225610018867) (.fork (leaf 63225878454323) (leaf 63225475784739)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 105015777091751) (leaf 135802102669463)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 136901614182553) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 105015911211163) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 35738222026805)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860085)))))) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638576082975) (leaf 69823216705583)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (.fork (leaf 6912925767) (leaf 5839052807)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933166964805) (leaf 57729796874311))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 114912455614661) (leaf 119310502125765)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 6107537483) (leaf 7181279307)) (.fork (leaf 5167996939) (leaf 6107521035))) (.fork (.fork (leaf 7181262859) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 51132727140427) (leaf 44535388921869))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 63227623530515))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 51133264076869) (leaf 51133264076821)))))) (.fork (.fork (.fork (.fork (leaf 48933972254741) (leaf 102762974726246480931749908)) (.fork (leaf 121510599237843) (leaf 121510330785989))) (.fork (.fork (leaf 134705007239381) (leaf 134705007206597)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 67626341195851) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 120410684874907)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725718605909) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 139103322218709)))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 123709890961617)) (.fork (leaf 123709890896033) (leaf 9445746397716005191888))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))))) (.fork (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430971941) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 135805324288199))))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 61030211084363) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 62129722712109) (leaf 68726792478821))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781))))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783)))))) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 70926084202545))) (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507057856721) (leaf 132507057856689))) (.fork (.fork (leaf 132507057660081) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))) (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679219) (leaf 8255365235)))))) (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16309313747) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))))) (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775))))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))))) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 68727732019293) (leaf 114852675792889672658419804)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))))) (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089889) (leaf 70926621089857)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3547567) (leaf 3178761)) (.fork (leaf 3211529) (.fork (leaf 3326217) (leaf 3195149)))))) (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3522833)) (.fork (leaf 3178773) (leaf 3227925))) (.fork (.fork (leaf 3277077) (leaf 3326229)) (.fork (leaf 3211543) (.fork (leaf 3424537) (leaf 3277083))))) (.fork (.fork (.fork (leaf 3391773) (leaf 3359007)) (.fork (leaf 3195173) (leaf 3326247))) (.fork (.fork (leaf 3309867) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3522863) (leaf 3375413)) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))))) (.fork (.fork (.fork (leaf 3359031) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))))) (.fork (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663))))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3457357)) (.fork (leaf 3211601) (.fork (leaf 3342673) (leaf 3391829)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178841) (leaf 3211609)) (.fork (leaf 3227993) (leaf 3277145))) (.fork (.fork (leaf 3178845) (leaf 3244381)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3318163))))) (.fork (.fork (.fork (leaf 3342687) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3178857) (leaf 3211625)) (.fork (leaf 3228009) (.fork (leaf 3309929) (leaf 3457387)))))) (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 9663807495)))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (.fork (leaf 12885426183) (leaf 12886007872))))) (.fork (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14228185172) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10603446283))))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 647179) (leaf 1695755)))))) (.fork (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 86871082516496)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 95668115193886))))) (.fork (.fork (.fork (leaf 98966650126366) (leaf 105563719991326)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126)))))) (.fork (.fork (.fork (.fork (leaf 139648580960286) (leaf 98967723868206)) (.fork (leaf 105564793733166) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 105565196386356) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12885549120) (leaf 13893107776))) (.fork (.fork (leaf 116561118134336) (leaf 125357211287616)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536))))) (.fork (.fork (.fork (leaf 139650862661696) (leaf 14228774996)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615)))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [9, 5, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.upC 36 0 [37, 4] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [52, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 57] (by decide)),(m.upC 41 1 [45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 60] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [60, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 3 5 (by decide)),(m.bitC 5 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 5 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 2 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 9 5 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 17 1 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),(m.bitC 43 3 (by decide))⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 2 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 1 (by decide))⟩,⟨(m.bitC 51 2 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100441602,5100507139,9395474436,5100638213,9395605510,36243148807,37316890632,43759341577,39464439818,43759407115,39464570892,43759538189,81366276542479,46182978195472,81367350284305,151736094461970,81369497767955,151738241945620,327691245096981,433244361363478,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,50583172648990,59379265671199,59379802542112,340888606314529,464033908625442,464034445496355,464035519238180,85771840229413,94567933251622,94568470122535,376077273894952,376077810765865,499224186818602,19596021803,27651706924,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62013018166,195732667797560,230919187501113,178140479787066,230921334984763,230917037920316,459649822396477,477242008440894,477244156055617,512428528144450,512430675628099,477242006474820,24430153797,28725121094,20669894727,24427991112,28722958409,398961164933269543421546571,55572861004,58794086477,63089053774,55033827407,63089119312,63089512529,63086891090,34536232497912903700564,204530908565589,178141553659990,169343313154135,239718501879896,459650896138329,486040249208922,521224621297755,486039175204956,521223547293789,450852653797470,521227842523231,486039173369952,521223545458785,21745864803,25503961189,29798928487,21206896745,56109797483,59867893869,64162861167,55570829425,32174977212080062009458,208931102888051,195736424386676,477245766996085,490440443531382,543217001664631,477245765030008,490439906529401,490439904563322,208932176760955,204533591281788,270505364787325,208931637792894,490441517404287,486042933760128,486042931925121,490440978436226,481642737930371,244119770468484,230925091967109,244119231500422,525629111111815,543221297156232,512434432610441,525628572143754,244120844341387,552018464051340,521231599505549,525629646016654,516831405510799,31947657360,33021399185,31410196626,31408623763,33021464724,31947067541,31945494678,33020809367,33019236504,26576785561,22281818266,66311590043,67385331868,65774129309,65773605022,67385397407,66311000224,66310475937,67384742050,67384217763,60941766820,302267762492004626020765861,274910391472294,266113224183975,266113223659688,266113222611113,274909317206186,274909316681899,274909315633324,257312835670189,257312834621614,257308539654319,556419732115632,547622564827313,547622564303026,547622563254451,556418657849524,556418657325237,556418656276662,538822176313527,538822175264952,538817880297657,279308438048954,266113761120443,266113760596156,266113759547581,279307900653758,279307900129471,560817778692288,547623101763777,547623101239490,547623100190915,560817241297092,560817240772805,560817239724230,543220758712519,543216463745224,279309511921865,274910928015562,274910927491275,274910926442700,279308974526669,279308974002382,279308972953807,270508584964304,270504289997009,560818852565202,556420268658899,556420268134612,556420267086037,560818315170006,560818314645719,560818313597144,552017925607641,552013630640346,218839483159155665702949085,4107749085576597727,30507002302834934255472677865918688,2317670402008590994683928187107,35421892403824187412710,295012731564574974149791976,2416686261896018120986900336873,162181069680248262223061613017412341999,2505817944281789580023870296305,2476109802223759500190707257586,2416686261896018120985826398451,311907879299243541086212341,23909610725211147210998,2416152824,4026765562,6174249211,10469216508,36780085502,38390698240,40538181890,44833149188,3490025734,4026896648,7248122122,11543089420,37853958414,38390829328,41612054802,45907022100,120960507810069,129756600832278,116561923903767,116561923379480,129756063437081,129756062912794,391704363136410020340699419,391706724319651455163306268,33650680691584670011677,31289353326164871090462,33650536567599693697311,394124871286943072905269536,33945864629959086248225,186939257491746,472847183614243,481643276636452,468448598135077,481643813507366,472846644646183,481642737668392,226526510551337,235322603573546,222127925072171,508035851194668,516831944216877,503637265715502,516832481087791,508035312226608,2525699939344351588937154597170,25962752079892577304348280902127924,110874169654,37635807919851809476921,2079965361398734984301899256123,111947714876,111947911487,110876397888,3050432971794649084212494340417,295010370093067964573847874,114094936387,4209126706414113260082641113412,473913975381508598435877189,494455678061052546466844999,2297839181240535331792960917833,3644784427818549221701916823882,2535592586705838546639310328139,295012731600610359648588109,2060145022143449308805405741390,2476152119350389026202514690383,2139382855178826834701491671376,113021456721,82956423506,102822875475,696982703006230876627884922821027457634647,116243075416,24989077512599129068293972283920731,3793203039553154290014651683164,2060145021258005580073207730525,291385511383846930658562399,36750364204313750999393,461828554846805749273661795,278084965896596592349352293,3268312835528038054057002471783,291386101679666085457367401,3060342529211794655077981491562,102823137644,30830500685095895032031022117589359,2416750342639168027681126224240,102286266737,113023684978,102284235123,110874038644,309521760131563357258617208,2535602258997767020459779199353,102284431738,3773395991840173693419877044603,696981374102783336584288512231770890441084,30551231273664879989119,2466273990020326973536880857473,110337495426,696979375635865440794415236090395668844932,478750269027835068952154501,484784271504135513069195656,3819501137640591754,3070237586602510439716137669003,696981373615926277934134157719443315626381,37783490022612003590544,2416680216824144127087138705810,301050571450086497807700371,308304126367774272855937428,2525627403204806843238224007573,162185370026511246986551563982979010966,272040926499750894441730455,37783417958417406103961,255110504842989654262878618,3783299521305122794240196153755,470287788290532664729211297,105505984930,20771653705709708188292620749050277,470277161668759962972721574,67797605706495997883648211980384342442,301055294375075096216506798,2535602259293131225968621687216,2139382857244862184151906390449,102283776434,3773371812585659403319760785843,1881890116753464537387530391991,309522645683402684265075128,20771653687573164220604610439745978,1881890119114936044387171766715,221259696305929518148522428,70456386216624327301416111297609929149,102823268798,3793203041324257920264383107519,461828407236833154376339904,3763492480381354750471275680195,309522645521242297663721927,10304702164991478401066422056653256,111948763593,301056475002715806500065739,309522645683343297752043980,10304702166201142054406405964435920,227301223792641394119971284,3050424501049752422387882791381,37783526058004213338583,102286004697,3773395998924588214412358717914,106577957339,111950074332,3793203041324257920268678074846,102284038623,3773381483992414502928971338208,2139382855178826834700954407393,3525801946881099906468214346210,25475964356764217491936660864537060,3525797111177821447951515521509,308303683627891108053062118,114095002087,284125610047548079492993513,299846811385288063056613866,3723878399419406515654096589291,308303240906033340366393837,2535609513438380739706865816046,33208120860027728302575,3179184781248341435960600039921,20608740716741349593324569265902067,19472925778936856049552736868307445,2525695103050705262467712061943,2466266734841771506305476989433,2535609513438380752900200043003,297430878405763610013012476,3050428136091370625695795515901,3773381483992360453135567819262,2357267556533577324569389634047]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 32537449762602602630076693941315112853925135473417247955595875019074103863114048637158121991405498672512173887986829724283541643177996411570799929264864800029939987408788621613933997827380383276956836866287248648948443558539646239354592693989849772437149064495965985915221818072191795966316874149932622082693313621588815664201898649921315715781914917318912029449847773072718973438830500909366914715002403661856621746128186718790627471951816426857365063205305684470500875511835483512814914131942221877727640762494100118227021608855420538063132574869522516695740508509787997188344342794899937859024035975763635563799834525202416866622979881463863467943018045544952913164512271396933149152095021826813155135737997929370088647773830666314556464681827119927212591776862391439820974336087501781805399404042332127719721058019333766917596465818469695921721676500542416672677236421809671142996401535529529475069633330962240083792854702482068083400908988528443105882682867031903978258264589389262657140671948714778824660096683249946913448267414667503710181137683984412036254290499756163659105501244032128174406500147001393094664572109495817867446466546397143557366137464896255504944832760472393260810827347980847645313401123170378103403474977530100770741410569460563174790360270286607320749313182397247681250855435408066804178106880475312742060200732807813474134022833371999115724383786756938509360464142045880419648906442879472290123595933390051853280412119861723563647290916078813558747943531278463200679459996432469477755210238015355046841222066768350335726505120240639676359207329902091377216887686349872592691183118291372232461085137613636017569648869946912052053608776348389490393855035307488264382693569002810775672383288524320916368380510511063387406952337609938324792249014576595365278085851991620297015089762000861479003490386266876079730569992976487086283104507363405824923392699964238636931051707757190751347498192612577132616471369139453755437521261055933700064298514717542272643063944446430553525812978386755775784061206752119010197604488709644515739257245706933703144797487628939496334590919009070410572519284317196961205669737368025509932420592640130236160119011114200572857064678059293479928310475004435981770249525408754737739975828843963074792524863410163349467841496748412269969897857138936223201558448119592101990046793002394731560338807847502205499917143210773056643066652511636153666504642390818332831745832102539217307919735934083272365996961589273316682217549038761299323778856180401536078879811164522484725175840648961221116756933175076740051992405061363229423475396467608032438608389224835533076049378377125359325911396641730303921549604712861283169367690566972929597309424079925647778976242224174675050006947503328920802490827562404270855893343048337897667877635644870770498750877858829198575478598460014446007111748933594701656541191766811226045484064533614262663710465974221874682764196628530900432160440232167604534285018127668529929008836097396503292889381251422120927625249062022535124103166990176856562360911716337151223942112578799908062308019959967171055116073501534228916398724477620202797853268320493885949359491184876388416103735536892449040888564685273555344838414507923996541335269968895526444438178205278246866370219913751056263723419235138766328199034473326787788583725759658905098423313287715339563078171607879834645067242631730422310546749793031258367847604143608442793399676070904573286837374849388154993188007429460253439132053503800639750644174065070403002229680702569435930762094992952783202599742336140462323850652235513309603185297204855364688071970838680523076806654049635981685542819081578328824292616337217186914766570470983973315501454597542873593933836402856099008108300732624564545091178112268145236452050267612901837367283590442191307852295618364385369052485522938865452502951740469816482087979962807919783545314440667798143473540380683017286614460928068173284422880386012682782908042516230352654656436586860615621039958534953218149047726661637215422857601322231764612933364273475202887219292699178792703061833880350935426393964235693396478079828588123371258270091461753682108053888781677815930838413515041597228285106826822758078992405368189795291655922550765570581054589267444392057404579131627244183918484638656148821745162054423004486207887883472528022087365076367197826879967938412393704219147422098082292937153115031955366581960536227840002)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2357267557714277038278685790721,309522645665335495506235909,24339961183164980636176186984206857,2436495720376259463441191571978,301050128710203330052002317,309522645611292299977789967,308303240906033336071000592,309521760131528172617110034,19554471362786811105982609728344595,2416735827707048368196607939092,696981374102783336584288512231770889916950,20446481439912136338078776878895639,3763492480381408740881655829016,302266581756288516842918425,309522645611314291016176154,2476152119350389026202514788892,195869154644657168963539486,101212262943,29856974740725743986936139547644448,696982703330798953933988280747377105998373,3723878398533908730519077163560,30830530399284500837764638853993001,309521759915355386745229869,571742174276351265276242215810086587208238,301058836456188620449813040,2357267557714295065874019062321,291381673758449879160754740,4594126867935236664,3773395991840173693417729036857,70456386216624323759461067773664432701,30551177281039104840255,309521760131547963826410048,111946928705,372358007887384040822149699,2535602259293131199580342620740,37783526084388465644103,37783526090996810486344,2436492093598800619557962945098,461828554846790351815905868,37783526090985535410765,3050356800613450082208637424207,37635916008439206875731,3783298311641415349487571767892,30992789678531565876414272769593941,30992789678531565930457468298039894,116242420311,1938453072505124126963317885601132298506841,30506011840789780536677421177148002,479948568225676996370371172,30507200398640320596599042828145254,301058541254246842370396777,30506011848043778176238361639555696,2436495720376259463443876254333,250275244286140389312664205,479958604479581744309408399,400169500385016218778800784,70457359891139638563532955323616924307,110873776800,86177714849,696975387951878086046353748768250269405860,16795033614405725789922482620338856,37782985586462482764458,23204007592447390939370031166296748,25475914766627096899847914417197747,1938453072505124126963317885607733932200629,696982703574227489305465605738508566008502,30830530399284500837764636974944952,37635861965243678429883,24502240263406274219370601326875324,3783299521304960605267365434046,114097164991,4209150892753042071183292895936,2047375332365407694500056957029573159162561,253228318989209752806616308309103350471,696981374102783355927101626065835537732296,4129908222390964493305439720138,691534197451419366315262964140858274222800,195868859424670205243167441,1862084288150113367563436200658,276871759909884336914338516,276870283918123871910335189,30830530399284500837703066202313430,116242879191,30830530399284500837764638585557720,3109858930269051490465220039385,3763492480676610742045980365530,309521759464795296782258908,2436495720376259463445486867165,3060318349957280364977865233118,295011403236850093464883935,2535607095586705459660727423712,577186692633903738565231746518846430974692,2050260844790016169625061921514,301050571432061101766021909,6277856092754401347357466512850429316674111594729460634451,2436488466673677724694029636436,6277856092754401347355472346288669800763277770698280834002,2535586537501155177725037548509,102821303273,696982703330828645146361929322973008729069,137590676128194314541372534267340362742,696979375635865440794415236090395400508408,75641274258057672752312505394058283267032087532542,30551249347444801999871]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 38802382097184394031282289443429463289054830531069151405596209350476364615973415270760745149676866797055563212947073296616709679925431840262146909526716459975707052039339098625363794663109356869160471525198141635474053456781490267477757397669644834517396785478640913762377232364681063970794478805634205014799382560493508514648915908250449225607214337853599813916888360823772288823396134655423263428499969373418633753113241665450541091905850253793656155237801232868498903933262513183011761136719390513721977509562642446517850045903811221973986831495910381980655251318143198191601957136098624831239929313533115472947953169740159009757196023184085988806517428390938312541901355493102851901840435796427042775487746617311929671297700346679520297689588102492678736453992396152050265239000719191670257373237750432083523126612784670076593432650151950100092382353563012092640048993930267591248058995580879342724590392849190098026281862487283180966305629782590158237955285441290299122718146421828363032849904344810135361201399741741912600813306679061823917040136931655213849434362741028375852488183559678611533009383637750332475171216716545001454067320346297221564184299621788125300138787365356445708944326562595486703315071235135341361925580106108666274710167998370368557063695353890411903816515595707390421086229748363778005991989382245496834856625346567995567382368104498520094847592092574088450621326360955647216017167103005365866067620961779694404141291089060136944525460769213296396254218393717393285697575608686109040800867012774955669019796732227355294571579879759502939229259931151693193190278077951159686276246349562952016054707324386847473405736867368877051064605237752336620016673039617789763318546654181200292033992390445190065399411276408033550533936831774655593894752951690192431261589826411897069984375943699147683388062414661609986904519864847450618523287667327660243967072904258128013213906750588261255579367316504943134214430576501929039046131903825961278620785773450084216513231270938865732580448747330198267451955661801487695622387456530647547910356052918421071102245579157368982002719818671344357516916219979448474042870012368645244033688902899206431139869784328392837893755902067206394911378544683331756710057771260676567249310185806457669688394450351580503843348483770679136016775128488186122472172211173014947384127117533412707852421501050562935725575609197405181635242883333690808244525239737860568641264493441185306303524052187241180644408953370989528271148404800958378413424114796848082503301942963870766061375845524881202431648575019812212768662118256385860671822292534515306546836825084248469962099967845551572942156683127233608247272962666900987756264138316558294728993187963092177525378624685264725906847693197529946873278200619862100487507743039397221360088127278958615158716486129545918341491908511495261607483119950380488296871542753754841488488912655893199929019412520503847801857477279887192386757669468517545046870190666235430131015032438819058925061087890032756698661515876861094944319771295655479726437859060593401743473370719438898495373094801090938680628616865106346230275799950430071995315512515517487731646315302262515835835848602437506116235915851580433852898752259992574062763824)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2060125676673734074760981287958,3763492480381408725488492254233,1747775317240073441326516306448485392192587,213351479155282403686396023352931914842,250275687008242279992562783,30506011840789780536712618435155040,25962752096817538850997489246409826,111947453557,86177649782,3179160593728676871368181159031,3723985993964926174641589589112,162184964378319173067663356096038966422,766339855072558758222184727155107959082178685017953447,3763492480381408776077034001576,374776154674522877107836074,250275982228220416476812459,250275982228220416477336752,2079965361398698948907810526385,2476177510334501825987165656256,6277775270982437085624616821781270440749995007517937538244,305885979580635437107123397,114094019849,309522350517430315079472408,113020540189,110873253191,3179143669062061910572315120969,2505817945167323387350517880215,6277865072220461108423666728294256610529740450861833164185,109799773596,24339961177119318538449306784011678,2535602258997712979467032630687,2268127411667032521142139196832,461828554846790343225611683,2416716485041508486718147040697,1822468994867658184605565195706,6277775270982437085624616821781270440749994849172157011391,309522350535497504375313856,305886274800611404637607361,24583548243775866126092999677253066,6277775270982437085624616821781271651446774163593825261020,1393958760277942824848657805214158786893280,35340392565352880396665093528203736435947161672768899182913600880071054830,51427535061797780360539909125688961569627574379764771693434353,766336932069284096416348319785442526516139373152867828,42188542559557090409480238171851456873815904284875809136713814925272880639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1421215514180414286046112255014323591981693871791944739442140365574555722687872007127626172424572256094978103228214674584313966383703179418366487602027371066384302391344283280189153169537363671761941051054996323202540081795514242646160444646298504436568901332172936222669651917140176093579438866460296868937701222873802047281167437856875271327450445344955008459147741128747967738080956201607683093168974801468681040902813384281796286724571262653616255766955582011001082934635435745084786927634737521095166098229339211132760743569228983043476761890786495089149535004984378892009982775603384882245438935387391617466229207614827475342910305825748033489869924746673929644888985576663981918124376601597324236381371152038522503864121262557751458435515916128078415000359127687175472656046641063156408372089093571915022128523877928531936171189369785504409166807265183109106044196325025364489337062351164262170700458250381104460989935543092375782250908323589371139621273515240802636079027399706759785130430047611298082164312385094898420646651779993800980743157451257219626887139520337959927688766855000330534461100104541630992514654323899625835447215511196486682170258314462781573357113768199924554675787175649719423480046018740491940419355460075618936327310079633060341502994144895479650345027656393530827239257184550103974374136988669436585077222030299229014478899763690370456240760876047787971432159048409746186863811029294726123589604856047507364388009039626027398047847632604633172057375728140933846480540375380777232683979234721925252305912405643280293759241066109153202816937480931400753328427422704122546108785866222330072719620656695115278668428502775112060580737126165604824952063365573081328515053610694994804357639712401608736690340747613628507392631509857459335177650490803364169839602047995468351896565603058692510962995723295023232050432323937962086134795923316182769700105574694162035143059649758945344637223585626262146946444087377022015814409231279477968890474799914457672307249342227691075314998264918385392452580132855195806850809140872681795389621210198039057035785828086578817408243283383981442456801735795619013954072052255423615795983769328530945047111459979031613574429234577949096618003087544958903591097286988907206268243856610552931311374948515394709985668453026102721679490616843548919596009597368007922469930830357141558667996321629285651415151639858630409030335653856225212454164783473892618116774752938858400296663532649653562852363461871538317596961751852986170548474682610082734326914351614846188792820956267459103670631175525168761599180385608996346846339801398701708578565790524138999435908475859721820499126102544585999437839113159488275918058915516466030525592856535704474231975846408551150490899857863733846835531794965736904041314586652449816237312106403249610016142893223361095405887161550626820055614714325050616453726444381972944643417303923380103354571936143074841618992248754766762493345876481249770111518121901523459266886237842747389895448590677894439779255593169055030414999496576984)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [372366714822651027402135139,372367305118461386107786852,766329989133598277053786233131224595189963404200023671,2416686261453242200230059415160,4209126706414113260084252513915,301050128710203334347495037,239270126800780247130634770854611949452,25962752021863695313052503131985805,85080896313544063617944993504364599210,105504741339,67797605706496000835523644320311875551,51428148071986748129098009170424378121469618397096746767783933,2505862675569808703868814104574,30551267084731485165567]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 31311846483450259320904182626685019368951686201178706331746706538354748159273899764340359535401043244075518001161244689921437145893595583069598692685306052093249416517770527172141469954592453746555787294702222696553022269788521967243043388805408274680516380272896203428050045684884321490098099076911443175620665355722267155794656569062353415121027079977693128565445882733907756584740039725145906449122796082026742184278885600346401421505325925614649168130639859372011291445283024729400098827733569377722804239594374757990006116263885955631808941105878193620599456097690668476100542419652642592550422245678765323988556172716889516445580748868356906631584147783565134472970224302417517270129948522093757122623201255798849125119751598950901767342998415336147717359583963773021398626978341612384018310839045163583897151690026332103252961969470294629866169669084957706808196407271533585617759897017061467765147238755505406712476926969571784027425997296157836489052195124256021220624180995213704328483870970960824131162026881534416386650230439628693722743099330520596201152688940643615238176458097346320862031566117327668059220626141948583621668099339688754706337397229519411838334607021889511212637896761781174105648575945979313728862856676992779917789122074196145275218975212033071083427008334035127254426118115523751459788860019583650662903669959204322067403811618264819930589933091306374059593351393472804421089896558449881822220772844064547514365417624435671165220865590414731350802532847863887782620456648373217723174597382925030765311250551315945881372710965397310433678251969755340028916824892207516624972932051400901366397345646139656954372676393824989426147373924724529794935586819289899596769275375657289542838722615756254316025797038340356865872249810505459403018190639720467555164516473889133131589622248512199330100626214597427170374886990412864435462562302768813163307951363336818493108048636930502666581026590070769147875841560004242170678679741939385140717091175524568597134174872727767735057736127707387970052240174578349156288577299582902516122426421024394713804619909561718079057111269992860678275040201474711605762122316163288967575387574893387693703429950885739354338742195012454083254132299069469068730971353994104959063319511537329127410735670761655689978208159136245266826344088142404589897300887167752837213055102258545229535827851792103061124970510390480665980953206655334394125790926415289624488111557115316764709966860815979559208886660449178314628520161374640406150283592102543787000959921684809306955602433520694167310466520745991262974429852900772717563110407716452682883506621474151067516524786055142604054884785971537908717147989414887167877729515732166316240996953756066631335326908371371223754223306449913767109101951570341110448207084100927005556492475587616588384)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309522350535497500080347139,34831632655246777522185,3050424501049698372594478258188,111949289485,696981374102783355927101626065837685217295,83086648750900355681845256572353124369,23204334447303388507430738125690902,84416120135595684984141948115236296731,489630011036498777707059229,84415795448678549124482310457865508895,3723878399124258614864468776994,32470161148251430590500,9220223581589710578770566136371729792775702976441353771050,30992789678531565876407676504610859,84415795448678549124518348053125011501,454574999821002989960435759,29856974723800339718409370964760624,37192743583977506773042,26043881735241000870702729293338681,696971400267890731298734947268478200387644,696981374102783361978372380764608531011646,85080734054267234404707669726008055889,114096773202,2436495720376259463439580764243,23909826915584906827861,28337117550869238257751,29856974733472189105270564448540760,33649779844097590302810,85080409535713575534448343484636207195,85080409535713575534610490663407589468,35420667275173707651166,36601258895891119216736,2139382856949588158390166886497,5397335738024768376079646152432002429725317218,499305255254843856231798885,2505820363166608626787749042278,166172485690399667443894345174160054377,696982703574168056086794538922665426524267,34684040540910610684015,3773371812585659403318149388400,23909772878986988361841,32321614270791040505971,3763492480381300700669818607733,25962752021863695313034906650056822,696970071039894946381681397786508253993079,696982703574187872805471228394173193689208,696982703574217583366414077520770772670585,25962752079892577412450068075026554,2436488466673677744489534003323,37191554706249824999549,3763492480676610709047746140286,37486702611429177890944,470287197922664710911760514,459410703171527897864083588,2505892906980809658449489991813,696982703574227489305465605703324193921158,680637185043761743939122031412482794526855,3773396000105323967916474636424,2139382857244862170956424648841,25962752094399687247816819930994826,51428123567030448913571749045362256098332249429404910553045131,421300192474785470155281029759092089194249864594798642494933735565,421300192842632296295243580509898420578775633230482381325414602894,421300192842632294833741943178995502375090800514199361669482059919,421297380676519947170139254565717947173444424982939139077842573456,51428123617914089160659128295500560421967937771701566765963409,51428270737486012285989530696815166851649565170657296391772306,51427657673416229029362365492394022771821300163086672480082067,421297581396640940016664435404699448015933216457355146393344710804,51427657673417325735409738831378877215374512464208813584980117,421299188236593507749999318447696942049536114132005905476638644374,3451282952243910018706084202574910101958819668100257646708586343471255,421299188604413393664414922937918621651505428803651386303453763736,51427927416580684005754475515202481621751279467673151560128667,2228553225847157128276899797148,34535439789602838223005,30108185121534821669022,36750039967126250625183,36159672105764133968034,2476107384224474260748643506339,360275538129070279925766308,442483380261475680100227237,336094070185619924984600742,336094070185633119124134055,319167042423477278177630376,319167042423459685991585961,324003335781555780356020394,442485446314837330271344811,355439244482730615270086828,423138205676134613663029421,308303831273901288814713006,2505817944724565500779637282991,406215605402765844656953520,406213243949297436000262321,454574999821002981101967538,379621450313938522672109747,308303240906033340366493876,1901697158710340250883289225397,279289906697023172663089334,3451269786600415325084507493251981622918615919730545447369126037592258,1257898213499540007081870235843,1257898213499503969488221247684,3723878398533908715125376587973,3763492480381408787059264886982,3783298311641415378067088447687,3109856503562975099229216086216,8600633083084024328786146398640329,30911660032861337989466484223645898,35049271596843900279592537636477131,493256788495342665231177932,493257378863210619048630477,4209126711137056274081923864783,4209143638755366494641562392785,113023031506,116242487507,105503955156,475112864947218479671548118,475123491568991181428037848,106580187353,106580711642,489619974782594029768022236,109798791389,109799184606,51427755753132306126292592917766949208727514226601443357792479,51427755753132306126292592917766949208727514226597043700668640,51427755753132306126292592917766949208727514226597039942572257,51427755753132306126292592917766949208727514334692232461195490,51427755753132306126292592917766949208727514226597016319138019,51427755753132306126292592917766949208727514226597042090055908,51427755753132306126292592917766949208727514226597042626926821,51427755753132306126292592917766949208727809590683802870913254,51427755753132306126292592917766949208727514226597016319006951,51427755753132306126292592917766949208727514226597025447057640,421296175129659851786588921182346847917901842944340557006263195881,421296175129659854710127435507653840786698580909297388836462434538,421300192695470814350229517837076410934138478565674596357098608875,421296175129659851786588921182346847917895796544282975398756096236,421296175129659851786588921182346847937713719276185099922958620909,421298987491937620107522861365507155062186586913429259260861520110,421299790960959749602660632346553325643487848014926150658352912623,51427755753132306126292592917766949208727514226597021420525808,30255578934535570725105,34682797512225863112946,6277775265501627534224965901117928631015056579113818429685,6277775265501627534224965901068397731111979577222008051960,6277775265501627534224965901117928630867410549138894788859,37783417951811477477629,3451284597949457225024805048643351078811504570657498147328131188824321,2505892906980683546669371758850,2505892906980683557664488036611,4169536812676645655879899420932,295011403236843491831716101,2416677798529620899475105159431,35420883269812655397129,28272842538332621298333804379379984365465207883409512660838362228943395082,295012731564574964215748875,2080038451905889861829583647234448985889037,421294366515112613972958582062760520500109695177240884409338861842,3819512132756707605,2416739461273719756116578146587,34240472021809630517534,26043881732822558899625518589286687,34240327906621554661665,231610021646284496273225997265576896919102908360843041995886321396922995710242,25680461966938727684388,37192960029468036307238,286545674791597047582169384,2436538038388332704989446871337,4169644408107663073605274310954,167502525477800362327216208234809530669,2416739461273719753907621894452,51428270749458633877410248990984738133547101848865587563239734,2476109802223759500195002423607,28272990836142854035983048775514742887347440871939325294600518133813254456,264782796933714012697237818,166172485670591416561271010844742588731,34978161647371867461948,28272923436276186159383562107977025338270756779078268943169315374787631422,51428123567030448913571749045362256098332249429404910553045312,85080896313483610685307660606423374146,28337333651061303843139,166173297343346817027320409715485776196,696981374102783355927101626065837685741893,3763492480381300689674970962246,277154422952952319775224271699651991881,20771544704115466870209505277253970,356648761246757522306832725,279811905220486822755186768686405523799,253227345304788505297110627480798632280,51427535025874435311944239356994460526639370897934191468910937,2535573241531253212169137592667,421294367201682589998639089820811501005646626163182357410351585628,277153449228916991009379161167478528350,20771544701697615231096797038844255,2387020430027524740010880538976,1393956765381442145304820807643073762957670,3842681951956134581177951197543,5709682307679990462751960078178052320597383529,2476148492572930182322506865002,24989077562165678022353925388540267,2387020430027524740010880670060,3451243450491802533666476793482893049542331250696486426768297992558959,2971262829455368706821523380592,549962108708018707482251286044621739858289,17039076246625870066642097822865778,34535493832798366833011,36306615475246240864629,363895527150081636599208310,51427829339859224254331662536902614520866531309706145888115064,37783490024808610929018,309522350535433726526888315,95841589628,3060328028448395935792596392317,51427927392629594191921071019911570319363683086240360894470526,84415876746691321939933853713387919744,33650626648388334131585,3109858921414632362678089488770,37783526057994817870211,2535605884888971500864774478212,2535588956090574128724740544901,2292346735076584550212145894468149568477575,26043881727984345999176293940337035,2535591377779136125314677610892,19148892559436573398894741836929421,317309547632615659758158690172641915485339541842368914,3050424501049698372588841572756,593522905270037535316515603550956085778837,31560479239759029987970100188420503,2535588958451757370159563676056,2535588952401153170626883099033,696981374021624002115110838920198847863204,26043881727981984815934859117730218,8533964929522696756373612802465063509227820287461816408494,183443280986085054783424260130090391983,231610794817167653731679400093424022257667383438243366431318357670310507354552,2287986436843855914930518727097,2416730997464618722024078580154,309522645611320897482627517,3451287888958547317572661370449468872680921251081072042031854426429887,380168002392596665094567311982422365111180523290696134,3733781917667456045622029195719,64283799593532407711179474263694245324730005849823305041680845,15543218844328314406200534782880902070005113924767064115227403040133363797637429893585,170161630486613643551373873888166386130,93546855044315599488170628833230514242443039349206,2069121502376488532258625379062502541662710,25962752079892577412450068075026935,20771415992205584307080326826564088,421296978868407176573046135848550635516008024255303707416640002558,1812557013401037635675843238399]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 235434502134733422329196599098320539457468600531195398854031047107757684558919715447359434492283603363579238995002506553802109564565709316663506630153364336729844302916123017272598639926451795615030550706219221254354243337102359759601762986320576434998681849527583340273573092767105187418242326320902029729711365198135986953056923004251768728636541476992411298410759249144131764372393871244621961497527658028660083887172108302500343757698330275187664541600886176818170556177036400742427515671545543658888419955774063674010939847260976291575151390631798768440674057171615823904542250781932796900665915946284486715494889256575026951727212423632061410712436350982771624658844073817657471722316636264547570184126672602880504461016281221460270156946869181831472230760673751766873415985792054916193972913013827750181451689999470095632837613512780168995947138452106900105174704865119454144296048169981144150359963621365903158175372096255397730974657806899146299789103937124298340823753891723522531194471608295804000807912020305948498261193559085921394143617811850696009517133512937190529380657285708547800977681790332481896881144365497606302553774448971197871666323497122021846521656521711814312223444880363410719883085102144808868423140159416228429091299387998010913720692806762478010170800434841132986200462627803249518120700427930394385876852677543697579809533592009540828812556538554981163065626350533100796903820250700637044444418161344369501448665750367863470254167665211579579657236195356528915298705958615571664677174136004490438488104226805661973866299922596394524173244916294935620382749238220847020809245845651077003804250038994304909095112899746883609235154285048890067832489899015394262408010994017381989567139959450193745998245250173997499393304284101623340093917771715100485693840481072350470772111737008830798193742378660881416841792959349398265545164404776445372420696552929830811905725831507154041509028980687602161043890301967959174432632522935557313381030376516125635852592792207524228587397662859497344301363138815607171703938908523414197286035917586029584719498890875651455877529907394159581051519244228647907334083880603296977837060028966818082343251987374582590390676330912950084137991739735022344980404915917665856307215260756862671508344698496105771959453741423465715669310605359487434035795427242276372642956558820054336179370941958849097919934187696506292532806179177608687414224139825755578453406761205603946023720702011441210105970185357014843045364318135923158309161600972934509159348493340221054039794393255645831823123391278322281173263621521174695038942156440799707158808237315410278946443879558540499747172362789900135867298397325806956913327701467641783181988384320898692514244836257128653958417025635229990896235766567117255267231330697869358366166169730134527340449665767259819992136856775377787530677558395374667758588036767198511844620405090216797266887467199248331490063554379728427803574954340950076430012205191591023347185714223526268962785360822169383411071741263752746988848049498078136192933628201863050991039792112137053090571584792165042593785904176277907934232581907966953661187909517277223075130918353160269605784000725062365055413450623111941319774624073340009058680727614151187864811582958603344498634698697338619251939530594549772870384384169849308594161527417045652973824736733628481052261160191871356070850407328366462211773517284178383888300654341973516610775718981481458704042661898009945593285738320187566463107074775452106174588561875575923967018762276172792551668440600172888464193910064169598813769033813539941485264682683691056169701660062155254517849891759718756128653476230063136419487172795972192301744632180929191793911810560486443810895027988328783135354605628721224002555692172567483638812118254840421492252058681135248505851962670815989243294882943458364045553095094624432714050313618195389)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1812557014286535394409430161920,51427731245178831758965848940858420232563985772044112666991108,4107742508908419589,2436553755900015493231129434630,11419266602074200938909577917991763968499259912,51427657673417325155590363669582675535445837375351414429489673,1822468997229237788991648176650,295011108088942715088804370,127329198869924923544941240999610856334256449316007131393509368034269372951041437127318048,1897355631142237419369917792684901513460141607527404264235041613686345406354987560,2535609513438380746313332136489,2297837972314715717163786213932,159526183382859106899611852961393154605,11419277493768641373424431439905300105243662894,64283799584552210409776452573111922663932567734393236651743791,10705354159050819778093613131501812223366928949,2228552016921805903403476982327,213351398025643981552613971003437980258,85080896432399607344587011642351164004,231610463452445059800088420550096676197083775653679954020377606046901201181340,7847143503971472795581311260192698405868931978357143214881,85080734133499023252970383310096603939,2436525944407193544710496557865,3451269787805790497778960956601160320726792378887847225983089616788277,10714353057837957005104114275204469433451432042944194139024700561990488006185587879895016702122838,25962752079892577412450068075027287,19428586275173119698687958220492908145659847086315515947265571029948761416087381187419,28272990821329496100803522583441355259031951023080331514642407981067967327,54642171318980363488133975129316707338978154204648177245592421,528258390753972899834599631831744753721329494688793443779084262270,10680978260401692785040457474102487980182668010957375089445116163179380327876478997027938624314243,127329198869918587078728424649341695452319235121000941150894021604237721064003098276502436,1897352916602429975961674592866712102635955070606868238627780238433095084584377262,309520135791156390482877359,19489294678055174109600026964384735277053822684613550793132855825653431537003572665285,127329198877329283881952946058265265513154253486302574792480170995432529624474000200539091,51427927416580684139558946706386220470965589103563320596011988,1393956766192807800893858451092503752317910,2371653598043593713218744899962513201374493052528749475564836204169577025481186269,12549966925287287764496615141921415237149041525858141840282001754843589737227345154071604251597805,231612230420829598186546840071674200654354720426523091310499164476233224821746,51427535040843135259898755810214049637907969350995312387726323,51427534998936037132661036768664141700893174656185296789871604,231610794817161070909760347930996258772587928613869898155203862264077583031290,1043087759971321196502691479990272746909498456768736244096714792812525611400339853495030422527]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 18428422015998992819907313568644122568630935969218476690341126283395609930518033350902815589646668216199315516229291274174255750610680998512653144633860160283124915959001778339738314037145307686415139545933557685003834932348626588033091555455543106824906422479383840361857143158113373194400736547938565297571138442360428453573393677192376485103023598066905953793598197626755140997378154704926172118976373131471996168583664409406425323509278905724430555717455778947373593957272803206674063411749026647369756840832351690150804893883816635235836365036412390537032182062346984499154057127704504748351303534912064727708307023541552502804089845305265988812722250872395518089333568136461071246599102582158357033433916718193724403744820384246096747509325026903174821436610729844956916276901476860413068758164166349442262648866660767890970926808638526831128158337226635532575296046000423530811278299482896621195608467790993605877338432734786557656315428373414529704359253316073518466394845336211821795071075605319784185715463899715696872228474784152044313058448539896166531951366405810539916863186601827802712386003436838667769697525021390119362485658213499877713540150660788792447964669622330008185692227303467477632901311439941731121088947734214766225300184978703333952685800024448464648486247921430339935255891580193526220786452871504129942594513492260870030446851478881944928289788527341074037205956177078305551581794541000853593672327657263629239327112892046301362555724232980706933716819909789908502637863932020965374802448302105960502678054898845941086020746597319397854350093458316883906703759088698270248921181823795270578092519421433502166449485274075641589537967802526889820572647123400875061873043644331896692791989986085161966695095623429474011497411319654839065660491845831427996393040027203063822667527176513193519848993166577051601648392068041946366770122683949547497028287953463413211197005301903904430607955255103078955546933779948839608050003263750871822716840888497307504402295712168015539038969042723744810137826671772087212230375074743198364032447032189929484873180382982750526631064594877152103364547285531346547267190289271346025721849359338016097973312865773114638296566744944259273011282656546726239142603342875776774957755460943276160852623580575771612092054101962525574963504208545037602431217190618752316411849215177143188040209936904325309577528764111757674558421149387852354014710405359508755233494957159791110504430829821909451939167971742190186399758131687556003894331780971585594568948328180377805813694213683411020404820672686847528138822403945246780437499255604411666647914324110972429146224687563737262874786557553298261105346217207139990094261912852189686407557262850310757155545462112153090156157792220477105894650313789718385810411697222625930583233662521064579664113199517736562606754836708835682363474825321568329841236055003823032026862746726767284641937201076128375147601712)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [87498573966248670007635259568329346760094789902792695392629956730781620317088441876441049117418822665,127330048802380323257573424928143016822952943379211584499136561469217552587640756149132419,117296925749523303594671346296208813093126055566472,1143519814512750412885471949269743342473934523786566798,1897352916602429975961674592872698778896304971846226404897994868155493294485707923,4697654125516992565572589660207336805610916738176624373057319615404227456906545755515255020874357060531264665,7847131511253609337235749014419393131484865780043226258592,4327492739868736612755579045935556175855486432833637418247694949784756,26527453307913839026290732841298410923112436661475171822482228595684000179098029859468663064100849490152542877046227493428486,231610463452445065425009105574549817216303109773025722148696301006210729417991,231610794817161070909858499482801700008665793065822611465507979957430188940552,309522645467177120492657929,14273849105749359146394141597371310345211059469,87498573966248669946926845830325222042717331910805351030022832325864029104376926727345180384949148957,10680978267364521733171611222395150712428308709726699811388407762782808185581322280773758508571946,127330048802380326349609709829958043843231935641903939122121784086522191986985932017343908,92084951851992387891714462748905686225155511950764,7847131529157628842634770755794977191350096782766388518321,3451264848679765230609268360625187369670317754902608258188628802837952,51427853832837421068885804716874511825027492094919807765749186,1307904426855542458566752638300596196380572628597554428215248694234768899699999068918714965469,8544974928193032787064339944914525156548195582053192191781094689532745919904947569768374345899489,11240800739487207386390720125325198492655656423,716788317931521327416457946180066794934021815067331333209388436459294450955108085476786118245431158742516,7725222366717234550236871790765904830478894858036540083752389965843369370324883300605572578685028786727001599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 218928285538375001450534306889233725106051330141329238186253218202637733724816069779541913277387226827024097082070773463840626332640975512006030825973451939937828666764930293774944721156695402148941534813316867674391993855602354495570547707608765907397180849482103628783574502829842958270462961107078009113827961083001388842169569291412592285399325295681702540292505082153564513839470379141171797474508995857766190400883498220887420230952774983134403122939793404831808115353881943029218775920816219636451263408381189181148333101389804952620417452384414215914434229753175580919905016859845356203570064146239885645676859240801426466745012555345199906358746004484626448570146034591421695058874860469781667149810471510146756121600455667797335926449128733007884675787420307168046439005357913083874200841187510444717003025498025299211046195041292079260075029634926828006250885478966968247263692757707818532062855222897981001069389718186641750584158588981266198769632705892827289409241224700426833433748996157871082731960047338093001866781017020664322381914685218350096371456404304550130482043455337582183132029667247744393039936265911355364141732018210590922490070970535613640754660277794385828354882444418033797556480403048952342197770292327686089471122544014662227797673013331795848669096164007564804771037363737373306973546849240790443021417761227704888402337314306676365113622720071247736419082421880204989445799898896269668815386587102134398127496963701093639862123161328642802842818047578137152451110104091204337468831499170885011810666187010994327089059876319258270670112750658728425998781178562002777777822363441434139006683058034492883041115486857856043077434238905867748248315061857013089154068058902755070785985735166643925618616301606360156975544105412049891953639668934067567075434692863176401203193193661628397116177310573165188255878091271532999161922182990223106169661162113583574954767406970698887480554174252128595152644673389827781876479586614693312299484936693820909413452388119144902257195211764585855986880570288061459489011517682742924429157512444176340064656849663369873912002101987485795609830266248889092461953327927331843575059771977023911183642479911246092545912638742167721318048742485120822058547961142041055200399663302677346200502793450564932569469355591219617692937265131270324956987640934634654605712976433768488950062680285394027646345098562152461433041705111760958006013695709702344516434909398006435492806073378267851641712449967820772801591697033610723038958483651166340667884481301667825305732008678161003178957698856381092296152388806316977957364906277685878900379237770651274915891499359888653039280048967746368543544811622019063322748344601107831227317529507578593479985597415416254591349726463706244804699074651895918478802716578617941427465)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1043087759789188566306867951824215945461103526079326673702689917323633440927786751782745513484,15543218847946816803903005972673708108270622971095164123429751194755209780944270499410,15543115096425609151704676257916043724091327846936452270990486675100145441455037914724,2357267558304572857436169510502,156867727846910454503139608633998450285,421295974360504981731010817795446170711072516535498177279765683829,2238421686427551918456736685686,574754161233924239740424139465358407788440177781743231,1043087759789188566306757523882667296440504569985842473509625330270692691768582792497616363215,8564504403381410833312734467189742661307211475,6277814176521175214360309482522061904716811842426453860053,421297581519261535372427065330130809289463193808217941707593260780,51427927416580683024499908043433557357917981566340602162224878,127329381009958575190050120868716889384912430101563962072262862688391844378683472086015744,1043082289233580647959982626441430572868222908942081093405716182354016214414454533355121647417,421297581494708679452059187686375857386695939341298770029602840379,421297581494720654632259728301221902738685289955135637086352613181,231610794817161070909171857670316790593703384306713934866550876174050609504062,8544930113400824631074634037711814482201718026325167078639907406724697759082761131559520824172365,2297896001934901052658784935758,272041074704264614342401873,231610462913183595676787705129456093064315189705242949046412433121471903965018,51427657673416228672528663579482546470988113895884055993818971,127330048802390277784809175242640238881599483649113317460674712548988271635572795349376970,421299791059075383177907551886281341330886971429397364195086802920,229796130930272461957302723103400012892750561483542685085946554529761982619647]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6666429840171438231918962887421245283050298613510162403414713114446896634767746195148211413487213975412750386948177242183287448714067472102481590032190009184709976297323177057094152356809883573165590801730899147574244830792884087387674025375300584072267686362999614515251458848698614492027609562979679187361032062975160334619560475891627007346624164722105900680328759061517759804996543608350183274603331379709114383508650732930821454442719652485271613890694596760013010430029313483526846244761450343805794675148461199909060006896997011505097708573387925190617282501377336459753204042643847863045871449505477415160594951097709912925825902683629749638126810480700739334239397718330427701619228997129244889784902071546297547710827551245039111069146901740576378101278669450914308267666107539002908905383881143365333031481475456659445409969917609236298020221740877333893657044304015843726538986829840977964386959704143153535896615169126550203626694112446206016891676397707900529002954514735773147733700318700761625574442296315736040240936460228322549820299860615775115675762608840025957270704205823567738471788291253115897337949687743478888907885086158783065008617971928965971221883315418624217000927645864149073149307548135088610330024763226039714657649965292287697939722183803661460035929108802476962643301072676687265192417074844202229056310947140530907622830128661244594039997836906730490765817609260413972915070361256899051780836701501334578554038198634098000974928862568115431777484665121466927427389047004424184341944691270805789610613759026675185024027920337963690433347463719631104417577010951943164505687563244057153375055839941840304363558667739873445237929742938498300521903894712977191648646177669474805372049735556380489703848653333154735079172835662387362749304067044140940731062171457859683811087848455770870453822889709159359009818776153846842693055000993167352917714862114804129272113688825898918558125476914604375389660629715888661139717841655053908846664113347875738493558985313846980405080742882569435847353835347454589268276385717193843116025977860418320828740055752444490049050561178534731008944862225577392761193446991125754750164287476202056145694475594141226696981841986711475659812736214590701402086115985014395959436420814675699642218264879607284150703123216341238479618587750779349546705375168762434695206645948100271432144130993635550126614858937910096880515992246497056013515094949659910708713087827606370539543681334388201650609503068148314327117022036401878642190602588604649238871669513807716988805799422987694733581254839001713627177441320040203299543270108288021424674209621242916055029465565275119689537033544130853990837016161617040403886640123418405899668367640577984699877735658237114487744096377326111855291752078052435023101410157472847884398762614568635834254025673571720434660020013)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1897365582024757910632691158773646009310378780651265151785858299924826443320631519,263883642161099218228120454721857396961,2069121502376488532262019579972065099391230,1812557014286535394409429770588,127330048802380323257573424928143016822952943379211584498568614318532579471703716117062142,28272586385923366261185722993277360806263331658872399635664696022347981311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 404436409848567328278886878422312232263858182763155286216451751141083951844597855856031920189339150849820732509198019262478228903137929366476017438781272943610464733699990720920691212213418358759561692338865568426284536452103992665579386287618472106275056319379900348940488341626334197235707394118576638720389817819539015138256571427074267725883170373338946499943730889634926672046967494495255787766274208106562964207987572050624616494729226853632701464186811621436518739702546338236079476228763865551363473343248084842828132920571241133054487150650090267456200020635950766877438034308791845075025522695038110798105557479424864067080726869683914102228734389167842814696840710780959050060051437914111391526319546911386776708537220394862149375634209247291673790138046586503775372010442418483307907922179273946077452788842127366572857388095261403752112949907422381372261872119334023185466124871700894096414911977806354148754624505679009967166228935806596595114879597505007767404817516169847371117620770899933167577521381009181688446034937519430001060352183795871561589109234678599600525682731313821287690180947260975183211602459872689870668220348119538876310860920648566192669190709432514513001687120039501204735669869296251434980699916046197682776220294668134782442740474790415382417427925884084828940078044739727151848944320224683430942669632866471765120416871032683024958173129004474953488600079768927713537507865755183228795075144695873702664331338252466049917812686595799721687609026054132215384727983056754680735363374345522062350105244725277276725715283064063534741928077620402217891894844324881081513882075689833414606193924700634118663536848174575046751294889966480980043708650045353106360120093919499336018698426649653176848927754208978145264299809002434880325580479436828273614654904693404282935866390338743177255560561214555620769742956328057775297537562543843872461303481397030022541908864499736003305545373031848329478037258570850400857840143663036891131876925137216921671174812401402845373238328727853147433959072961812843602824413324905934949032313058257568058309138855732658999266389848796644902013638925464820134789550091582941862641822453896420668661757651260736526451816497692771654127379600670529358261100489732894764767939941196752151559642698502678807654159728499303781634808782253507781329682803877892708473566055908544247489028173780930608695267317268160837755644407178653270920488924226338810729299991716102500171009697591837795669331203909868670441755272300948060564618429163691778639934689255393944161790739400531494097609895465281896154308974310661015317622226118848678045746553578989891647905744758199978986577260852759097252881176178764187327212632081801052012713747453457126879389800421203201029360758073768229570977901358014354505276837799678730978415489168207013388)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2228552016921805888008971625180,421296576962271578852364146030565778911826203934115010413034119909,231610794817167652927401142494485455099147929351631195370545492875105365566219,421296777829527120726087642835461267330155102736603270993684112158,1897365582024757910632691158773646009310378780651265151772550228454242014079198135,309522645467177110828196793,5709682307679990442941291343284903423822799813,1747775317402372344328459111946112991110092,5709682307680071592390374684877676746204816334,2582562667288423736714986639722521804497560838807530865156768348932624964615241166320142033314138706655613002050454889435,6228780282137381445522970502033270752124913022263361020912,1043088754617794015172123372286491192998455409274902699792897558587927697850674040235435140095]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1143524033905572842208604521604165945351135081501770270740900393103993479868345404381824162298109491712860307748318113788948379321273247863923270828692988485630164576633154990686861617779076108375458251046814510100357996617303215603642167846690821831771787989307715998111963688114899412591401176114569806311544020505303353539405963606587684510360045440261869952812462589079060768191326070086255072745015742170972638373131786803642390007556759324859384097923529188859865573868926370029263783862442167110495511240298528518835719087260952694022664975477500656679848725494844061435749626869397274345770500625623796450086664530597826593231237960803284286268205607795244112949148270042320229885041842650172091644140345516959440383983273291310818866790185611946385694695089923569399407475596310989751796952868833062580076107945250262956322876554803604367589061585002884082752479854315315398286943920292352176881627385386754970199371009172623060002769403056046050854302586267898308654275561957192462243773279741494869482958872185756243442666570032556828462167200287561240128410707192699845207959658711598863243887576477874150672598426435675972821204659878566011066908715807343165634923290254301026100164124580951156491301219058971047275917046152193041077748768669939541032168363444218081534972548916094234828638149327121811842742503916917315530014363176342886464669315246092240745047948936040919602220981090926177548856256087445307863039806783148699036640732936126918434969088557395395031631990339927247666637398063995486819791930684536448368146219549418390614387845211434303719088440568855265539332376620470992764831095442344829580591675556097247053963933571009849742504613569505693649191209246508994250325202027951078630922858231108685858856761972842179132375267194098989953702640396418120458732799349872737955421976977136339484153146461025073647053254073590516383688151308724535599706953700092852292045794135734404961966473658764295172155466092208547085460652590745482571016385728134570797809030352828246575374023829223464436914790931325707046333620649034786119495392950889569682366563681842001237541888211522195430961052322864505078114892248302933905547521825987126962188243950122619832632431475919857098588718866793338776474456833287427674231714814680611059051602822487680859329250842848633956569276318840591685452555217569087509754076592059754627642465203283206382019529050997532170739704205860173137143827502551256279990773002723215354934347299091141564388671511065179213461830555443810317592323842744264013671092414057251671146590318170245582014378991738402152004631796280588833726809190723450585937184830419260335688145438088754223661870048350092404914922087996489991904106770146767915667820084851466598613371339775661999251522162390960724742399162079378838988521915773867190235033905401777)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [421298786673733920219952502509997592266836116658488365520275285020,28272586389215178844850264572680441433455694341240339292570169140814717981,36455018197933184132130,170161630486659582732609424935191782438,6277841126977322868477475450397975886007269433880599766056,2436495720228595419067758453806,1043074329268855811121223050609950110910899268673315289915922218160633130379663152556344255552,28272802101705035757739398007954305520059838842183963564598347194774758470,277154422952952319775224271699652518984,2357267558304716977023365719220,2535588952401153201413209138514,696982703574217583366856150860193460921692,391675886864388206319206247559037121904403512029439253977628616029,10304662541236600580203819610645879,3451292826677398306431555728671840166467316339465986132366919038575992,15543218847948031956105743339080488277531321867815810022890331584436075556732377769415,3451291179163996778416519769788923438846141292258852949870506826704331,24989077512599129068293971209987532,2476107384224474260751596365261,2535573241236033231804097799630,20447154954256206821151155791472081,2347382171877313787907407488466,2347418439799962620914276738516,1372176035442302501195356399261015077791195,6277856097505084446467511550311400130332568585868648850911,1372178030014462924300625890233706544604640,264782501767785638741911009,1897365582356217048987715401266800874665862303430859845614338520634044496601327075,1393954768212717294297559864787401876383204,8544974928193032757421561897697352677649975800591443915920688875091598181539646427598230203082236,28272977346295086874295707701310122185276090309863879048741819230054688255]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6630759614887382957393834563589860645303434718216066539717556273436669922376620422467074318586550920450229824498876693654779775549199843402662317153024445179201353306901976599379459701053336700090421304154678488204965902191891326941333475451856682169022573846288095165340094006163363468306424786798739985272600729253130326055610593902717059610655851792113399707905852228670258919657443719191764488120800249335006130402050511649448976083559440043182366443079974209338585489355721344279527686159184172171841196501034738746292345065348854197593596491908811202876416363478776214087501146665047247754233378060936637122899324678768265710984350152639989199187628068138875896542706408636291579578568924833276501461176182471835771762777131296466493473857846252685013642758359908287245666666183745278723235626519247505231643580995886234536974038386880729886554680494691123675152080089305515267295177239040251006917591612441606444605146579051295149052329243488902432083092314601523270659693432980166931654524736845978379628534664435190204837479431065933959217591613201520413923680599969719912010315525547643427057438153037562783131337704257936676910823982736280226750043365046069561607391720238122910415648692075991866277186240600795516708903124952934067529747383490615355366689574984602433918030419822314010736983996325517742991188270880468831056811122972762808587372543365989956848913672630784005884300868689318397357244496644893343768403620841288500846740031999341451320079846738289148357546458199901925114926487326377481696469708056240605484503409449766801545934194602451191779592059077828325156579255476540940446385674375545510719442227120583978222155555825726758712978320936020571222883822784283657369844486693740032723873061700008431319444941145872168974572732067003080714375457945264165047327405235447505363486180629257199459284669426280136066975634565191178191458287890572018792086436716485610807980522541817624078298029122645308047280486036851064129135004358318252238792173266248061085761060173009531226621148076712529670917319708834351002525136623843757091526213048783724080921757085552086601013620316851806976746022115458753493009350821952848986228794478515878335058632466564891870788703402983593543247203925851953208936173448360007864242732485900961447311472156409255604048579512822268887556716794524746358688107856374790696937641691573007361113979975233532849677034111887172562414453062161989510012737841034000249343050337545581370967591398810843295449644756871038248759490479701907809603870676485730084479657668452820262847770298112086572949687845390423810547570938148125279969689377934351194883337875991743091928551720787859149685107446430038227615541353228521698290510484151714965217763482471946311571111924967946468501071830656378036521078603556151459586631283652700361476538617506411750099130632805136151268394698568976283088676422158089701741191584859086775692650671267351109199453584830618740366317208926004492562106497480133250422371799913475919927115099457655447980083914173502256820315603339861)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [295010370201167567220516507,276876482834883922386102002,309522645683378491520427874,3109856503562993133419739555683,680641837260320210849177688211651086853990,4120019202840044132796371838823,5397395620408969733193057233077596967095445375,1862087914484796323682153473920,3451284597949432675160577060521993458659947286203322966272717008316292,2535592586705766480255890499461,28272990836142251483244332321327340702340968158498834802609241395773745031,168822178809387606603971444087015483273,25962752079892577412441265270204299,10142403264407387126731452154554252,2476152119645536931389383813005,696982703574168047623575859793126546122639,28272950381409494737277793269956797500109356353450792309232802402021943184,295009779833293012843767697,264782796933714012697175955,3451251684643306654974254905150544640503818167587487836847827764815768,3451291179163898677754566938858898468729949313564454298778773338105755,2416720116099134423836301371292,85080734113695610434880810926969333663,2268172147088005049414071232419,259947093583189105867270053,362693684952231313743914919,309518217906306064357271465,461828554846816746537985963,30992789678531565876414268742543276,29856974740725743986936139279148973,7552473297155632507414784505151695155190014097629020104624,304684728399065841694844850,2270449032992933821782380903406934020237244,3451254975652960747789710930201060357867310656196450332039899145217983,421299188310165270352104501065586548999033856705980708794658105282,301058541308287839143503812,691536856231969060364920366684918390990790,307098446706524521676908488,1881891329073827381334726354889,25962752021863400093087530717980618,3451282953449383319010024087232139547096053973043639989538123444299725,305895130084535885419653071,421294366515112613972958592954454717961710357751035936348092934096,421299992220591016236767623547854808010186801334141754646384256978,85080734143402544010713867017989531607,3763492480676610735434146162648,3050424501049698372593137067994,51428123608934622744064358853226823675824190064695202805098463,3050424501049698372587767834594,18243686561002328203015378067816971579464820710,18243686561005654557808087485114705637470840807,85080734083981415483268999769270233065,309521760167550372834748395,28042366043833304852461,51428221658717685921879402273741565000017537706917002953009135,85080571794990405781694210867874375668,10304672454430092956116870290122741,10323273131373531958878941419881065943535282471914682132476,6277790243337075781098225312093652250318927137224386848765,421299188530856600859186765993366133239924925954044558225073154047]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 132485823550977769513712656335086495215454061777813583881949277731436131751459167928644781608275630333127095170709691350614274980513738619633185787998163413666114300292297541179554230505002883729370065601599586004609710960666686849660882527004992989903738201981026975361185133527292017332963977848599371206612996698763824610760228004059008937105841700071747241098074086755606512793529301404602931429583372818276880771404491817841170365382879412423953949346132180415403537608516776762611963910255519160807254484456724675475901744719915293843989915117717726091721087964844402611966711723200762056486361538591820240572052775665393811903918859854565680086656909459836429171017890255260371493972746333160915600869933791072214361758129936481601268154833381005213268120815169583294114616834941383729613634257326884602688139198820454610968493116513334074937081132899594781473767608255154115406250661300834316181427643521276144981694225378848944471704112284176965645665377550798493301284265677386796330981255580566522750934628822130023269873344780940819734743522601293126959618486054121732798567138551567001814130525076569579331023260366475071140773626608397713615710072655538760700950365335680784791389938744129361177093731158309046992631695274352516213811134929049300271218511890789821263440013599581106368100326992138963272292874590312736379228803282801780432529867822875442380469660063987606027999040529729103756403182016649216432986330888436383765477034234321348014745650828493830903630767087583020811683706856642958827045325363183254682476435264060842806534164072530806899210148652753774384140127893500575638099329325143235722505143034722972304378049370896640244229871923236876263567549299572602521439291301033657983463453411281682710535831389518606003007908263437838663959176431783498054677901120267165507506457978001627120279940250991419098671143491012224894706734595529620419240471636905326184102967871736540222121343700006641030071114640846552398089367794713305494935677725593416341692083037697311686368536455800342569893353716953238333941167892892863106761616633049142313569663334530482772142416422681040945970279731326314745528793371240822589158493576368822884242784698064623643796517444818363765437764070448659332314356379361066818075032648347668978182472625529153351519335601453878819315210981842590062241997748842113397645400936394531922967921106447327425750361428892086082911021353893136781289158846800357194062748191660380633419354814183869875957777966345514058921081729743117609181360822255047011991887629625426996770404394174768732913812989063110599812885167728503603264683814757775726137693157457806257877509188355865784288376050921376003640439169641141096963031462609861449459289299095154567552275394228299339272348736275457050943692824613519264454269026010601996677834259701409901928961905842925857170142340525313308887216718294641333758454762789079915902418266613952405623188578446837610501942997690524059174718491919618378047049616672919127012382554684043504571184193483163983413872707064856970724)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [309521759573011450078996480,261155133526676654541416450,3763492480676610709049088321540,51427535010908658545675793474588737756443131093496952159381511,309522350535433719815776264,3723877189608053051911195863050,2227012519653604516969650643044061765904395,30506011840789780536712617361975312,2386991415807583766335438628882,28272882986479340532641924728928616217673638352449149905257444699842979861,24989127097901136677734560738093078,374183153098463745821511475211967241250153042697922586,301058836456188616423286811,231611126141432219679491709515107290042202277641036546083822309910166141052956,577178715886279451109385750502753301637150,19797493857452180447155474391050274,85080896432393560500852723380489988131,3763491271455481086042254518310,37634781048553328584743,3050435381382074904257051633704,15173054942962997355906061826238506,2466267935355065087440246286380,421299992220591012946917068591483799418520728245204092841627133999,305895129976429699126929456,28272896440117972473307247820619831067766590132682909654046366973998573618,421294366515112613972958582059436882553658483825155060402419574836,308303093296051953671120949,2535607095586705494856106387510,309522350373323924439935032,44214974365898902536844484252674918008472383727674,2387032521352242679496432887868,222468326869545973668161601,308303093242002159461771331,2436492093451136588377058224196,2535602259293131206177143957573,4120019202840080170391631833158,3050406367162404153156858980423,3050387024349290319090063157323,308312390563162490262497358,36306507388855183976528,51428123614927877769023538935663395330531519742985942309709906,23041728506159402168703226862938196,2436557382677474330519436208213,309521759627092029271746654,51428123608934622744064358853226823675824190064695202805098594,6277847120231277190437543805315630433218494706021274396771,2466271568626570575564973418596,3451291182378069038348411294241391971939027109686721636732827663247462,25962742176372263129407868882036840,6277847120231277190437543805315630433218494706012147591279,6277847120231277190437543805315630433218494706021274396788,165508358440621090247257474014368934005,2003805897119490486601946643012169627084920,25680714304861597837434,29856974740725743968868964479969404,51428123576009914839528345383621956861326782666280791061211262,2436525943521749829172438280319,421299188408244984967521388000520677557486747209236811218484111491,6277847114750646050446657862051812310532433382311527360645,2139382855178772791505962838151,35049241881443712377145271124764808,2228552016921805903403476592778,85080490189924980418096507144166090891,30830500685096632955841576960927884,74445774203715786664649797383481403534,257528356446190115056560271,16414045439516299805913073099222574590314293396,1862080660929770536321371908246,3723878398533872664338930378904,213351479115658648808232851994165291162,264782501767774641478084809,421299991999890702975915957692706473392508084592219657916420368587,696978712887878944851374525505055321368783,2436545286334863663240038787291,24501794604991983818438259325315295,696978715159736605054662801764389818607849,51428246151702825047622275007552319426090086279464220632721731,307104349142302925967632708,307092100936607737649310021,2525695103493445145635467241798,33832128924828120125821589575051591,33832327020619486815331351280920906,1260165177169609706096111527340017896493736958324058444,40641149253296855611444515388341057109246990179180520415847362124650260823,6277802215958667201816519481664934148150969432278486657371,30506011840789780536712614140750172,34481304688683962324103680413313373,1822468997524277513190264514911,3723878398533818590357076355425,3723878398533872664346716023139,2179001770811017847711100741988,2238421686427551925053806455141,308303831273901288814717288,2436492093451190638171267574121,36602663981589582621035,362693684952237913229601133,1862084288150113378559626226031,247857539806734889492556145,2525624985795889471744608479602,37487243005998113794420,37192960029470452230518,3451289534462810384659580569435341111050707677810788544306018956781952,3050406367162404153155515984257,308303831273912289031694723,51427902914610961289800309368768002179808352190928456221370813,170161873984468820345710948465941195253,6277865072219792064288974388093974276401996256465074432503,93181881026587800012873052873786895639957403445753,421298384669392880743599053394710116084177666360165944167128017407]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 8428820340170545919130782725133293456762728909842767396447416230172317187867839966465719443146029338528577707356998340782789438816960238907593940764609024734762083926493769241519654486245825942797289277685982520798043243430355750141834501305325681252751432068680908184953998561442768149489703520093855799921259300424871376100149478309557438654353532918003663854240550773317155461281664470684183127995502089566366858161996836285689976593993010516449027068437042125427437757021971273292043252683187790483942780525000657135160700071453137232162585790920816816105960210620923891252314235622377025290645628546866857646030467095938490481572931094592376590506552367633098030122149287738619718668957384117969735446057667699725941319953488254489754395586436159126730349470435769700852142288067011394280384689082699619899024888097210556857865558474867930514647196657647428425166464078573047954031962003031788526282106453639091963462696510753879444809734593675849463032358891707514887407849408304670429677638367858820417507415854478504768993688710665577923544815803042805714572333415589035401940665791803321444873860686396484580727956365004293682619148605346117279192346509518923338593165638900927354937549996317548448223338089694844934090922890442403994524894182337580360588354254336779479061262262574401267220589382564713317842366478744729065564604347827607764409529090174716848976155425501395597461859415667855108032846617140191687420927514813730512290217046637093060610978670886525474830819942753526291655558061855617715101425251876492645804080283932047340932532424431431789478466571945239114306856600194689924779843658372898598847561110069168619600382712006407127395221102590856679027849292465464659535708259568492087502990755777856968084154879254362126545749608131480309040243692707785573697104469132568496917456651030185843120609287093319668285751039954519118036875788216321443612622022625018613773184306736253816595273410381275840908459174959494494806827265249539314922584220883919299379881344893732445243578392645151259122516597193592742251903352919026677679634040726275637935464734392703638050043454464094473199649423835746379098358241481914307609970208020241594257036197359604191614178565543358196106518114786276379840434817568023096244985636571785477827932003282496373328314740487000050299706864831946489265062948438881076608877471661103275587911249412747543969907302473748231346011223904905992359669612756968510819213113472623438444732583273983287315845468297307804421576887174824342371237765861976618412899733282447863940388165119846995094789296870177576012892435139871727863934366078907253512510157899835344864873022364138929676356316671038160239966932490574987500524733449759026878123689372686014506773260437510014979229345958627319811588919432020416051130372070853833825729040949411254412610825011521815026945529520293856853352966533851532955665146138708777550178072263341277274224271291823615063665913113300752545991610221378277641374453141821862175546780371342392774757484599521593652832395852593344930530555423116283703564050274637662879973493695915472145324278430664521145937899828844233390017620406909995389255970482524141554068371718471626544578083168660883173515712684542508555688478827659379063532352769209812175119187040868520861614)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277865080990273759236231339949460892537679957221967309328,6277865077701895075241699774001079584459720088699891264048,766340951198705085972775193859127719287353058648304231,37488324131611509566063,28272977357813016075676886172151915468223338145385475601865102891171621490,307103759657210868664347253,307098447319113042078870136,37634727005357800139385,35421856179289668889212,37783417916627104868989,37340443892473248230014,309522349994931395518704255,51427927422568456704515579138756687495176578657364581685832322,33208084958790971992709,295004614078322860752022151,297430878387744801109093000,459410555597586292834478729,272041074776381591135365770,51428221658717684628414402022543946476127377963799509667850893,372357417537512892522474126,309522350535479910310226575,291385954105702490733390482,309522645611327484350409363,459410555597559907776637588,459410703171527889005488791,2129479336930903423118801152665,279289021235282238562314906,291384329711228145885457053,454574999820965605759789726,305891440501511969968040607,1238086335987229865071686888096,421300192769030595561376622049341427613944494561817844580886162081,6277847120231990993955645056672496658432113484305687554722,3050430545678742395942117092003,3723869935610413561351290268324,6277775268424809231185237394960827414362417131733686594216,4129922732009214690340228737705,3783298311641415384663353436842,3723878398533908750318340188843,2990941722028486155076035455660,3763488853161210071018967542445,3451269787002174356080831072183771404807562930354478306167916626094766,9817805478959668766838805465541295,10142324032618538864017868066007728,10304702164991478743359784409115313,33832327020622881016240913838647986,20608176124192823071773857920723635,10385831800987052239343518724795060,421297581200370750517665845924261812969511711407773240934232664759,19960248367116178744670220459289275,85080896432395979681468193672747461308,83086161774936595842370646887915399869,84416120006802767036113277992681089727,277154422972770233947747054236986682048,3451292826677520933013223179063711422559807209290422856860194963892929,70456386216586847059251190246918007490,85080409288071160260177547784528472771,28272761640384636720108274485455143984834787161981423651000470138619439812,4961077789709088819756410569849516814822457746616255908024007530785477,299849172784728667197680326,309522350517454505678580423,2268132247370401051651385436874,19797493857452180447151076344539856,421299991901787043117673041244360414482589073259626315697542834898,1377589313209782669821853463667387065477843,2139417916241367092773257390805,2228535088418015971499210844887,2387032521352242677289356569304,3783299521305122785448399153881,372373504827760416759917275,2535607095586705494857717000924,2505862675570295097027421448928,1881890118967272017599482243809,307102579389785553017809637,37488324114002409990890,309521759915375181981068011,3451258266661535945785099740748457139781411040239019989250865171442416,307103760846235939496831729,461847149182795861154802419,696982703574088819461061451322748981095157,28272909946426008296339800676419794770784353778339936342260761316958841592,10304702164991035156725125017774841,309521759915322405422934778,430393531643407235837733628,307102578525087812459997954,35421207768704862432007,28272842528458790215662233937316798856086671856432097858635432434620345098,2535607095586795531661597354763,3451243455513582004685053854762669761978127260434103117633775321131790,2525695110135119790055116450575,3783299521305050719057461848849,51428221658717685921879402273741565000017833071003784403397398,36602663981590121458456,3763488851832612105955277450010,28337441763843861031708,1862080660929770534122348653341,276871169560024181851695902,2535592586705766480247299549984,3733781917667456036819493727009,309522350283243135798520610,631635859755516942799583328910709858904867,309522645737434879845346084,4107678716832426790,51427755753127190335322271256396774879904771674872411864869671,3819448340680715050,3451243450491802533666476704258134183936908531249008156640847496391469,51427534974989332760370920661714682434867226765522360813923118,307103760629918017554524976,37487243104964090768183,20771713137710893137283378075052857,421299188653489168836362410675503500278764158050942102416068619068,6277847114385270641113932132500891102353362627388417420112,85080734143406172115689785660422925139,85080896432393562271902303833058978646,1862087914484796323682153573207,51428270743478170114083492587981441652138510946534930578320223,2505817944576991548189960874848,74445774203719413442108641271005522785,51427534974989332760370920661552353827350593864776094444792677,2832676409492867695369397939051,3842681952546502449131768654700,522735531994914440973638703016856833370993,309521760077504764539874163,1897366485214446991330803457443884941080665121730719961689904632395678038784060290,168166896056856636431974375341049621384,305895130102515090966096778,10385851581424967093944713275091856,1043082288444045306495192870405049576022346774783637001321822433093176895617586534329771994052,3451269785997715442846501823716383048964878216958019560368204570536913,10385851615280202705440965206059995,1043082288444045306495192870405049576022346774783637001321820810470690788543409903212484209653,10713831521418396731654473472213120159890197471155620573942496277369665866222129001254928473533439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 109114295183880040311320863040646719716920452651664807429708870433571496646191077371355716920598758480697756103315266431215250697417573622541160891632127064273145287788532599071765926910255454923675492268782965306149996484111271083102399728053130119546442723992096988719396813263419996204661672928206215977866260261155046903113230876513198793952483605483880345643608938857709252532826397423741742322524876983611563427494110900220167743919357089607557411874389807450834970129175683860245338067040048789494935616130906556611384011909680121944066770680282672971023516515080427682273179358292706581875942093357228945861344757496503461003548923884330332423939852919564157545438775214383831779038800452986816538706118936220610650431789785446186837364876414307980823665821553578686158691740496334861325542197005073145078151134175094370999549077430392868808639494493398051594186249733408524117618848475290589645818811900960028108048257644606702327730286678393299773737104459772641873334195504168335617655861032482807584052791175719673278681276261788365447438600563188841420384979080873731024432179220856444382608289386334419550304407044240081288572438862145685533993509461854435414346398702586471404621454462366358488255933071519636778017275184357493830631332413761162552990106515007526653630570279577440915514294594888010425040277014826486773625629064072935596620204073647006703996258609297504683613837264758327598911559489266937649527051590757140575751120848454949211131709074668281331241734635794551836382690871788858605721056685279221906611227125965807629465166198371969980519962841287221381654618089589893151644682764570395555421699525296063269220380475493300279763378240135109651333143114102585906277415827708646213910357260394163322062697326184796056482254972352792521444520739377350441994219687582151628238638438834209312351943825371556523709534423554405991253512493363227361241524359669286288897850958364449489244076115833006342813055612475307065093657714956739635266457595030123435612119074647097251647314899326085243472565529179024005078801878055953288464036670810913343796270435703040544209514550500313155136501683074036475367347776579844816931023174180884105373770374990885139039110857511264964915738430411060201982390586061755417646483300179261101171263635880288670873819530763454327499168207938804281291412741568979323592621813874848622650123115180942972044281584082388815668714380883105881284657256422249846655622678635469399618757766553460007185101384805183847089782346401079629726052525850754534131949398295169784796568668951281990344473192234150727934652441136885460292606626240642451458994667524504584295428378781439433364513480804423594980115437795054571446951446012796676871018666747974863626567872969314933867909019734363495441093822546776540508094517930146084429273354493655210384281046730226870475678523471694302535239015493536615179551759245530974302366992315779635367038312359814158244611307245876467703956512833823053701550020941523929509110113047542671379171459818340328568979383224295535618395788687360101383713928903548629980280339264566814448361868085239977928759624782055105865798009686998455486589942330044148515375367077873183549978725053839800402420526117672085070469368481386203911690107359465261097997327346445594235116826082003061427255606557584514361648487841357110664852510927513026771964426991314810883210195342599259004887494)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [279812878904908069673603906664735583316,309522350535444721643170928,2535607095438789152135241968754,2386991415807799945715159051642,71783180105351550847581817539557469581,421297581200370750517665840478414714238711380120875714965660937641,1257898210547538440969978752428,6277775265501627534224965901068396521594116537847755681263,257528946796050270118653425,309522350427345129734843891,51428221631767228882211810720404446523825626689159077646675450,165503733942275805557437067794254769663]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 55730016508444440637112994688428044567385831656268551904876945414251503228373409327750101413279285684994081940046203734526517242602625168049912512049079776962930586797583393034694066368164055719282213944624973509952495327960825996580883331122634334364107405553106408329727413189220955058393268548252876413013464291154904174996338311961316702997254398052909812532032965025994189822959190946999402992447195370043706707199543184760920800927233542717648896460208531541032406750297563525263656158111206721861953500275220072549600109455855360586493267098410156744834425184349778996988612616243388443995556311237424898520159349125177333266744865844654163461520824442939111907206388416025962979341060557780661824713508102084579472335173691787116296685014682163182904166945380366579760411807472636599131646799636577367203955291497763463936266336400730431183590944147020096218263409148352700296843256561774723910534383757639256507558435827719385644902742939105699052421105635989726757597835803151269543713513992767225670147048710292889192115854960147505895790479815098502892391842238648466315712143693283594776829836980852556499793800055112526075306886281165565493663546039398541789106499473963218403193900709909893985445981224439953412173222223092087688432905686057189306716340006678398624054298171948984820610600672474232543350903816177226237927938344637000364831275127907293919653415280073886554164005582427246529127549596767371096124180200530177448872215640466551130480636730022845672544881471682957808692016420745829939155535529050734373318518866492366500412133289744871033206940576955657468502625902157435400843226144327911301034695404196391037067787193283924437127150963795697448296732870458606972787851292390495336035789100521450919893426845094729911838923967787443525188809086514488565568270946890065353696879972546507694769190570188500305942113567011472291956802982242125731092225180753803055410219383575382799929987044520590756613071308819229739121051667072660273019971601138445104096839965778893977790747097577068938332801835633136422404104175893330474203716886479709587702148707846700347866982754003987938169816371852656281334207550015453038591629976429055972333751653837243302219406213396802143466825996794792494503612255599789797928944838466253358022981246766908575384547986371508561294061160839197303623891297301994407233671327401677549176056310461938894699471818749521329570367276303728252591225438059176074564724131440418602962142803049491733174795817939496055572907876837940541602869951375142022584809335017745032718973889416172545043936202727303457198214292232804732101630248713793250481905852444047148450820753019785951221828307555173521168775627964693915317229649735964076480323840739055807850562027957383394716851742762954598688065824595005272986664277819323980385574075050799843859597453994159405184175427848814049464724652356290496152867063281)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [162184639830051325739460424228714720772,6277865080990273759236231339959370458071356882925739486776,2387020430027470696815352229447,2693850619857224027070871645769,309521759915375181712633419,222465965398034580274720333,3109815400085126236027799547470,45749042318667342392912,3525789855851890215112350805587,461844935573579579212279381,84415795567535306647334745246839352920,1897341152050750335767994421275852271861651053280257132983128521089478987729743449,5298050814461615832266041423181416863846564598360239074829923799674458,5244130921127314552676707393007377602499290309515157929867716579176027,5459810494464519671034043513703534647888387464895482509716545461169757,5500250414465245630726044036334064093898843255281147855321152590458462,5338490734462341791958041945811946309857020388745904420434530928963167,5244130921127314552676707393007377602499290383267012416750668293090912,5298050814461615832266041423181416863846564672112093561712875513589345,5513730387798820950623377543877573909235661753740563654678752681668194,5351970707795917111855375453355456125193838887205320219792131020172899,8544864905370466804705059230596708016768350552124427802773366901060166497767588309607328782691940,127328409334577125381008673170159876596461510687059087680991220063840818429057558028430949,1043074329268855811121223050609949709078230650462136421769580447381662052516900214498620812903,1715311620482971861763412278313866571481932851535390222737027078674948227537229598790076542569,24832019504032173014478671274523598784962801599568890689055206668307693132917262986858,1897341152050750335767994421275852271861672834010196104228703180004137538227940971,8544864905370466804705059230596708016768816460700404030294405198802731219282858432327759098424944,824300440190939477261034229029968724071895567511891439503391404770169001076632518140691880832544467463793,1897341152050750335767994421275852271861672841986537733674276705831933877132930674,1897341152050750335767994421275852271861776292479353279499103365893258323234598515,56377825827973983317622,308303093241988962637885049,2525699939344351599937371057788,15543018717599746750611410299091781811091492943909008337826362163901810231423963180669,2436492093451136575180234337920,2139382853850607218198875582081,2228553225847157128277437034114,19960198792695831695346800077254276,2476177510334664072136748510853,2386991416988733892787251752584,4040782583748739252703300103818,43843344038264152980319235713887896577587928243220191269631544552885268108,309522350427382523064331920,3451243450491802533666842302696701619321583070333081442993678644063890,1897341152050750335767994421275852271861553024706326686500794577663573039792664213,37193103907133142904472,3763492480381408787072150285977,10304702155319186526508251350576799,30830530399284500387288126004833952,3050424501049752415786249105057,696981371100481597020858298937996871642789,696981372966463282975253967034955984940710,4107678717906169516,3783299521305122723869572935344,696982703574217560394166525173456816287422,1043074329268855811121223050609949709078224667805808515716270991945494331954267497654294621894,69999533304794864064143845217048232073370747562838605718293225489897710980566934334018743796864331472,1043074329268855811121223050609949709078233652753213133190468798566005952971851801113941454556,35126762546024131374814,259946060457403796723379935,309522350517430324744302304,227304768179903626968477409,287751354254497071139172066,272037974534283957713120995,309522350517419321306492644,301054999191141112865402599,259946060457416992473525992,51428197156747962893714803347878361574154931834171755448413929,1257898213499882300444222697194,3451274722712254664997831291176367047862142560599621320634207789559531,3169280050826692272139925958380,3451251684643821585448972766040961509613796946626847908790803453357805,10385802025136883935279261779668718,10304702149267915897954249730961135,10304702158946406058651975116926704,10142413171556249846133802480873201,8276074915343750101992632363331314,85080896432375420562882314982115389171,71786750255154611560057517348058443508,83086648671663730686843616574586760949,1532004245303366468759401766027691897021236983623034901382251695348118764896048374379704430326,855685300840850915363855263486879473043348195675753651774737445081223650290967689638652820068016810045175,766329988865989334671418755429167870113621886421610233,37488252056408374030078,1267801731894731082500184092416,307103759981399656179085061,110348280337824833009084591246181799307020939505416,309522350535431527503638281,309522350427358332196892427,276871759891869938404863756,6277859094679567251857878377656386085904345501990582136589,307103760846235939498667794,3723878398533872721526152507156,51427829312918267688957794118424252423568623290161667683823381,308310325320560923475488534,2416686261896018120990121897751,166173459780896683451999504693614685976,309521760131525973862297370,30911660040108546434440618560204571,276871612227832159625391900,37488107835667181907743,2238421686870327839213845851936,2109692848188682590625582427938,28272802080309056623772387941774978039987040262713640404286252444076650275,299847253584602912997945129,766329988464554142361446032845263542485082885804437293,13426431681889259134246946808126044473337720630,232135009168210984311369530,2139382855178826843498389614397,15254075620891415865506705872924479,51428123584989379918034845441296472209702327637505360107056962,299849024472060377393966916,696981373615975810048128034555024592482118,14185331984741562371715562240582791960742662949427302001583118071376226213920866794169545378705223,3783299521305122776650426036042,5709682303027043301730011855023843929941487437,2268149173217211279009762258766,309522645683363088960827216,1306838495002627783661404677102453683695443,328834907061401578908135253,421294366515112613972958582059436882553656064940462129797914963798,4543172307781397918015365000744867204984724628280957532241974426611543,307093872112330767941447515,3819448341754457949,1263279692931679371526087973231215791353694,1043074329268855811121223050609950110910899261365494876492414101683498265609421706366480035681,421299991999854773052950333504814633095209882241176630564385894248,231612230582627134637966177921692337480187927906589627196199759505038146711402,421299991999854773052950333504814633095211091462216225559137398636,4558181610442862446,290168910637725959495102320,25475964284228668315058909844975473,305885979580635437106605938,2387020428994507089476137135987,37192959791947214532469,304677643984518454491656055,3451289534463104638778703525418651430031446046902195339769242707210105,309522350373271147880820603,11374741344233143026665970424520516869722550142,16876995224698504949186386939391871,421300393734365842185202542396811450445976854104265365968731418501,2535609513880724191750686420870,2476164204180808097877741514636,6277865072219792064288974388093974277139938129793716236175,2357267558304716979222925651857,1307904425216074644509723140631990939271639172802202939930062232204724635309908898573082374039,766340951912508604074026550725352932906131344403640225,309522645521136743473459106,3179143669062061910571241385892,231611788776489606768712866148320920567912725886583026925882983800927803584423,309521759861241826231234474,85080896313541645766305691673683799980,2971186667128732985183248461742,2466271569954772120498770587567,3451289536270713779141568662108683426968770155777136195167572999974833,1822468994867730253194719408050,279289906697023172663291828,51427755753127190335322271256396774878695255559447423984512949,2535607095438789152135241969590,301050276248127122172587960,2505885652245102110209297264569,2179039251644037018878028165050,2228539928253491229706305449916,17039076246625870066642097822871485,301050276248127125394173886,37783526022810445787072,3109856503562993133414639054786,30830530399284500837738257286868932,1450496943559488670548514338820647410545241959262692309381399441272761942846559770906303082450,83086648750900355681845256570205646805,2535607091896960308352077574102,51428123552061383634814837440206826271229590035443766428872663,2535607091896852204368834637784,84415795567535306352132763886609215450,46408252830416905764208795625849718115499338051564,28272977339710657649367427381888655155310613645132778912579243046572830703,84415795537810231953065727845861961712,903974209010588070967430214778590519933714138139242482,2505817945167323387346222493683,315249872107582774202087203350153190084177437146966672263147429009315509752970912138532253571897305839964478018629631]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 254578776202169455716909869962599543490074004811030928666388957865583937054349252565195008032596803303762520615753607342039376656991023959714309734820519639239015754492989658949419606753596737237995471980841007654759598507789207272596214376367224078028796159314067246369226002932296522559887443841570141232235422868137870550051174298777455471808460727310729546227087931085400240728376693258082509475976776472007192697430322645949349761625206459617533023247455830536717971322199451052730202645775641712580637781188988975219027705074474299634033024157018837110854918236996502923047698534299473384678353303999729009155240476422529270343760948682146090302366919856854856003654788511249784713832933900053302088877202625586954537696564566255950385362092063692502436436386118787333498685397546607205070613490808055301106067319539159954014631610558206606363056019983927520939595922058895223848026927575549392544039374703735603797857562558449418702126444864241895920750293733808677046632558766059586710923811481079272257085376793527657292247415803012920395276466277271680640805787510577027284583260708176813748256596223085075306879479634326623779965636674514267194884974491720352690419497278906783713438608860945898371053658851928120736904740394132329869058399221171813066791079079269640804406286438225108407726228345889723568497321372905074826362226944693795339391049557619353676215820450846445537277900001169997534659268027217023723967696392472583413540035927202259490317359955752183109332180285614682743196059864005069036681214635718601210790350333406430929755093974256910963492690988289429428128045791365130244838960718138551426076099146008628741749087465537012356076962402541218952284021656484448133628647404433104977594599410502134597774652637805818978624653092745216233544648244599526523084594733988237290088902513105646496339794357599735316654009750782100967723542380361100603476260169025376969808230203669279212376516929772859350147618493926169613860232407887168924854160640995708252033588437077967767764076681464608171671969884156478088437796563399892057240551049387331124684738226429747927313253174429371347915338519041983438723595217179663622835420869576525943989954114418883368453045988698262071333063160979134182370778957217954378407403942745913995122359630555111698192781352840591823295414861019963385420729069976344059967229113069954202705814912166298872163659316972928347944633133988638764922261848408149984672624425023059821864900432866335032217759432111223777341322166197742009772306464102022050877469995515920080126225615573565520383621277991843122150643791512313836702637869610318988842183077966451832101374058297438904495848199266379831355558398215152326108651323034821311990832136279471135086729758053097282904873599433909088002158291493633055272596015233757509372167741179864379437084791015420895003869101156016599620934367169735105007644148893274874469754709017691303378086550057225437712363905240923522383900255456216001746282110707123248513086161527156894675997712521577056519460839186141307160695688864130485948405678672587817633991746414518925911764639253474717874202912355875199947414008751794789949907352828352950600585303729208579943363069307105317029740837824543508419281138740011328773950849301379465909390493296158425483429034252504641538346580044323134713403654761288819411676134711007595647983598509115527224355245062916207381667673633432216782803775021489617755138201576360007852997134212679657374536753130597244202315211946471460496976641370518381137087023715323337636697416773713746588320067623393444726775753656448277775546706465215410186252502153033231978399344435528942966371878984430472137864)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8544864905370466804705059230596708016768890083354321942260715732187569920229589865032984931020804,421297581200370751248461282413663945522683445739661184578614636553,1852180768130978254737147375627,2505855422015377411451396960268,2505874764828491296101365166093,15543018717599746750611410299091787798865128472447845971547063853016101820722975092760,6277865082451953982200470774554615092490952249954480336934,6277859087372059065203363786637961923208590300832284979244,33832327020622881016240913838125101,304684728399063645894783023,379621450331966111025311795,421299188604416386819768176627095102798042831751419765642570936373,168162595690993362888501136387050614838,1306809251581062428382219282824131415388220,2525623776427347999349089087550,28272586346428846355795777161059573334323665171623700855814550624428011588,37488324114002411827272,265991427100954291406811210,30830530401702795198710924717502545,308303831273912289031172278,25962682755250377431154673724076215,200723731946773708741708341159437513097,51427534974989332760370920661552304304908595345266116502204927]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 41818563006858432436559371218782217111013102723759994624023520918821157665507524946982999828522134245141002584879023291432498901411798198442031986040179703061606088185182815215339979150152919363831384953173445789812478417629265732075329678219891057472008998482681757830208475518214828031151765084970408890218639454777075228473743030040563753052643777418252574738241734370274389220808138809417051753166789870537891448265168794738696033194356932659773029311248572000372498418193787451223382330029694895277514375360258554454523933101991915164226085250030163141266194987004381825043911670886044661683794804278001366737611898036128208161185071868003504536940180875806013666606286423289589036247064733113739285160224310449540254350031673894725013411328956488543090400266802342863917373902143299455163642609500821925172560474514983900277141385018340319617975949702616536816056886208649728870251980656938686920491531098065001553427601240320418911448757837194763391809679001787086773151136960340719462354147624005590168033288547271361756576243029210384159502079739335831836978711364304593213706777893955094721749451115334365873600082303695017151534289922599936462868517546772529177019392145215261598558438138813669621241544618743801903467827776480723161357409036836953493847652196898734991813628053262457459979309749717896941698126764996819783453207549732581053349310773465178363625875676745751170616467428981312998439351738314605151714974304957152864075727486672241541416203356883943685689062677286395106703607047182789409976144804538736412065823442223771065042435395203024628265387848649790996583628748703525307777053407715180076852249512340064227074868562779104640467363210607600409428352104520648956708772071727564319099521050729548145445048840513855580043093776086239099306816913080940131234302811576380493565534040211292029201051090609401749698426316834378558269754148987889307707991503877334145533187827763516409298654887860537209615221121417655278810077068226040058135652001720764185468662406897323747594405471592740768452770426549426068868836425663866756953880993764764121065974095863658178417565173980647218412671258335913862419914430605508064859088878008848496489387681023662335806724269565553413440711176244157089275800938796379175901172489191163678080694371254757991637096064050199753451838895426008812559881269557915283843596861591056063421600346185544721051174932650280332462299027476297293845267202120232958574373335615007536393140439726330884788271415000265789219208310319191520989189643865734905774904742610779175905630939240637374990322994118173715726881081708125868794468641917364137845075864639531547262228332111725405148732793817784051325091353917191785502910026235411790863072897237417415132569648966914771726846111467707935792812554634742596558523823369806553000557225473572172396698652942446711804621301765980173184048864829601327816097177475539469010486769)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2525698735879272693659459170849,766329988464554142361446032845263247264882613337436743,2109677131710467892056150553160,24989077562166415892116873770611286,3109852876785516261938224772027,37192960029470448071621,34535439787401395221446,290170534095339424681735111,30107680711777067643848,231609027349945109346679006503399935529986700839875138303604555797055540442057,166172485690399667443894345171471872970,5500250414465245630726044036334064093898843250444854281043481092961227,5284570841128040512368707915637907048509746095064529701194652210967500,5244130921127314552676707393007377602499290378430718842472996795593677,5459810494464519671034043513703534647888387533811043422321825677587406,646734718562208963899663259665700300762520092573271371439199630287,640152700332924139731043382935470898742589149110737051985805194192,666480773250063436405522889856388506822312922960874329799382938577,673062791479348260574142766586617908842243866423408649252777374674,653316736791493788068283136395929702782451036035805690892594066387,127328409334577125381008673170159876596463702448991262423044488205769293520129420715176916,209388625547237776094166537880110665464103131290941189298953500814813016056790722508567509,231609027349945109346679006503399935529989359620385266629480368652848820532183,231609027349945109346679006503399935529989359620385229152041982739009849701336,231609027349945109346679006503399935529989360594059781942660730692374740874201,231609027349945109346679006503399935530001988828046054626355391344391885173722,5351970707795917111855375453355456125193838896877464754593694403441627,45058051395299292206907752745648653057219324095834105226711860563217232860,34978161645170424460253,1263279692931679371525645197321452721189854,15253956775020424180203468629652447,1306838495002627783660961901197088123171808,177062615180601644354066691750567310857573481355309119797534111483491448101386690784474081,231609027349945109346679006503399935529974734461221519348241525593697880781794,93546141169989519331231205181306548738398117868538,842228240756623434499153443534538307593012820752207679193299381504077879250941058606124905613818625569791]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2760616667751968406832062771172867943874464495338356936863576366374789360808662704953364480239331730297730911813410139053489446720198327462823556925020329491385143691745172057576968387011424102366313015816465397019887356453674719918953021532142891563168151146380504673271407912994482621250507022845784596591272395913521298583074785229116571284646010537196864111214083881108577034770542268090097993215457145837112064276291185654087802545853339819643879129043831955012751890805452504231804024810267267100719723358055498285371713609631805797371138631670681297913818722889429114545094504900976948677681062071756427394168598025301191929700126886614017446003836663554898349237435216014360926559634034610611456581631913580849768368536304119221554966581255435815895212548479612388659085844328149521247236756653328016682269520685217869067171856847402237736612927912676437261349727494921731978224024276715218545522796738558474638067042414676429634048401313818678041000880360151903935691509969181465780021859505712418571116087763467614061727855958699225721821355755226380429262816627387235796590444614878750071650650241689898996414058799196682269444838628317558277970366949985136447059052099735439647177642867669547436389975604054884105943730223708874928003614596828203691950126506006503756061001383670511988784394682427228866777384742994658840139492379528458959034375739210102548322606301547625261652955214544188693627187068446423512688224597150067280958257494621098996799320662426206315576543376911731464617268277223827325823526788528788953814931870203393582407729674260123384988393854402512867365002906534863533570601841106670144407096686853658204723027843106526162994352459582347879847623255429792483521455972680658248750445342355239459288135661431316690548751634260356377390331707083115122581544714202234590813675461423627748615252157171634199583438909975455685870898239639696171676823004153208813279622911415135178037872794666833195039734659680388302161959113100359297896266168518084861493102408734872425376548955913175725230229971904356894605166125120904653708686201664056966966020919646911068191043681152364686488033522884949207942648305980229384319116914919071359695687147131612064019304060845233438319838040188581222621851911500707731469521349263107685383503913227503823811539216489613950887661345958963625122464714557979560744101946510565418840042117113842185385744709283505219649692130300243272183491298987514708912742020106679491410840229504084047513955050941648364878753967375167539028562016766056976323614492020395355353745080201013587232801640868578640057145858989020689182918753420701526555640925465575817513884062394831427811315974543157399135140105673323614087946800496864612081192278216974944915631734325531228482757774776274705023833996251598235181119011804096931077112929637657823080340272403518193850714889819806425026873932118159038831670205229245054289401110796244043003911625299467513078284141031190335216938321326836143271903970403990797372335493257692436196306586220026054577821)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421300192474692671376863601612661867299305180401322134164196471818,421295371660622752130001558354609559279027947586285138516039349259,6277862079064438810599797906977158316500557200825580434447,28272586346428846355795777161059562442626141176947620984376571999007552530,28272586346428846355795777161059562442625329692360313054197235115276514323,28272586346428846355795777161059562442625654250532890359886088051385512980,671417286922027054531987797404060558337261138970319112902553121813,645089214004887757857508290483142950257537365120181835088975377430,671417286922027054531987797404060558337261139560686989651389723672,651671232234172582026128167213372352277468309173084031291206415385,646734718562208963899663259665700300762520101576183291701160588315,127328409334577125381008673170159876596456029297775444429553487577254448953738161505776669,1897341152050750335767994421275852271861754517063324257055928742724914145668641823,25560134954496798839619938706068196467786026768913719396844909767432635012972957742112,28272586346428846355795777161059562442625654250532888441334645584767890465,231609027349945109346679006503399935529999329804018264078777499257031073903651,28272586346428846355795777161059562442625654250495411002948731745797059620,127328409334577125381008673170159876596462971876567660881916299866596258528929910572069926,12283033731444768268779430225938092530845039598820976011505582291865749318170532375173306110850088,28272586346428846355795777161059562442625654369392063225386414876736631849,28272586346428846355795777161059562442627195901861090652631260156082271274,28272586346428846355795777161059562442625329692360314382452893614689301547,15543018717599746750611410299091781811091671404329069192949995278499900005934328722477,5500250414465245630726044036334064093898843273417249173182591307887662,22828642208924389910092976183111844912487819546804352125261004197148187988661745005616,211377918492876922662788066872697948824504955849458307051407070031407570869339191388681267,127328409334577125381008673170159876596463703474967114305646376512784659159506366583321653,21614088767163286664314781707832923688668637860755507787784925718199045174666801525814,127328409334577125381008673170159876596464068939601211878507341093919090546807104921908280,1230497058115364173231522204472434569151683368361775606021299405396192829618687384471980258361,150207160414473165677676050350638985492148848543126523312787400838232911830918897793971258,19489294666291395492996620247244699884528505396875782905966949043148986446475470976060,2525685431496448285460685861950,167497575985481663631983977054207980610,34535439787402737398851,127328409334577125381008673170159925648303132490905136290577893256194635599166815746667588,30830530399284500837718460707812421,28272586346428846355795777161059573334323665171628537001868830940578886728,287758586387105632583103561,2535607094258431808755455013963,231609027349945109346679006503399935529986701651280478103845921459890006275148,231609027349945109346679006503399935529989360107311666852552211758918075823181,25962752021863400093072137554736206,651671232234172582026128167213372352277468310206444003776947041442,3109834742898240070094595470500,6277775272809314132288245469535876481645348771084952319141,30586943388243852857990029369291942,162184639830034396645680959728705975466,93546141169989519331231205181306584776011094078637,3050356800613450082207563691183,51428246235517753167964522851598972432738942931801169626313908,6277775275366941997617325576392324940079615892771629872310,6277862079064438810599797906947436873454372040701134681272,2379064290318773863891188995024987778873108568954563451922043305642000073572005049,309522350427393520863950016,421300193161397351816204415470416555957167698914991452102508065988,51428246151695882736433544453713402867338215379116943218226374,2139382857244862179753859855578,24339961177118580614623372737950939,309521760167592153471825117,51427657673416229029362365492394022771821300163086675969750238,51427657673416229029362365492394022771821300163086672211653855,51427657673416229029362365492394022771821300271181864730277088,51427657673416229029362365492394022771821300163086677043492066,421298987393857904030425931138081782135749680699365748893130601699,37488107835667181778150,276871021986071593517462759,37783489987423336543464,284125610047548079493068009,280504588657459513487668458,3763492480381408760679576810731,3451291182378338802460932829825271628219094229028208816087340435289324,34156647478486546852598143961937133,10304662541237634246401288803169518,1897341152050750335767994421275853002791153377984356197675641879965868212436088047,51428123608937547219209982498424685256210441241516893655184624,85080734054259980406329507454762235121,85080734004695224972493117330371523826,1043074329268855811121223050609949709078230658866975250903516453896450055531212892798087804148,309521759627092029003314421,2268149173217211279009762817270,696982703006230871793214337769265763071223,30505942512520507894598563736073471,3451243450491802533666842302696696966455621021118975097237248629191969,1897341152050750335767994421275852271861787179521252805370161660792291366009812325,301058541290275639657805159,10080231900081063307112629899038183990490590144637276389280322614297040698071176855323636254356851,421294366515112613972958582059436882553656064940245792089057801627,6277865072219792064288974388093974277139938129789152834995,165506330457177641579229992759609931192,421299188138415009507941382438512483112130525268441661167958767035,2535592586705640326683054880209,3451243450491802533666476704230906941879550483990494789816851568539133,3451292822257239685125308734751389605757603159414267889782492704814591]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 880029529642364825738704418658388347479669508674537871945586379516863278093320510937331391509450021085365235439937154969736237766927768384818347531457272281290259434920024220399678086491624977756813627077249906245778295172295761802038210803137035028587236507531403049473397657255613137197392989520065206657586090906842248643331509253870222821073845784196882770215186668640235537060279927853734528780253634639910881549946321724552424672506666326218845766982778718848235627291198212474584894855224137372815121667219285218358421749464711100312416746286014810236999280514285760496525972842567053326779212575193079959044355339776282007317776218023131720704847945545542486107487076120523492451972995720587639767433795651030904330684296805224531486141961322835586047140378823903315658523670123552342712235659158475070670706500446176377145940098382000089341608518073684640672364771634802950296914367118217504664265173410121778378267499360128051591162706683807815540024099859151200653970966612043226404974627840652298587132130546475102443702755004227966392869864111346948301679267279874103495196695228246594697669654694710981954099866741164658144153955638096376590192382973417525810155623615364744664200924656437436432876103522397526649975673827194065164426737057522028238136167173223752027710722412842560751188927297174565069092877848664919245392982309879148317065811547218028854731253849127035489416024513980037870101418839410490011940813973952651000528029387975464564138396426304065288216302551345417652670898549053785539135852793993343442346581934204939496730847701664653924561946476689332904748724848884766607966674605220118172345966215557527633910098944207002039766230768330743594183011202014216311368241496699043804714381449953447840366933242817814497254938920078209249759681498192408813471643710481574085409414552527075292979304355704452343652281198929662082336856721564076301900722246768005381009813891832707357387069981153820372870515718667125433332106263343541255199408231495580595846878503404621465345292982437415817591666752794346313249970635948521295895633483872495043741172503248038911859528720537868698710923129155612438076143481122458467586883340119647592255769770312659543053507648382914829499375662517420293492805356983358831996915390933364279657326540725193538562682420734258520947930058672899235089543714920687186253412061343250642096036089828986911258888403465945399360898595577882769391785923942517809669392794061595199815218730653189969041032413826498611545742768302369049337230472415385593386303544140085943233564067668427132834197457496547188071860179408844922020797460214625719552831621253640399027709313563728582103848593804244445142054971547632002726061127461395319131289076528443915005986140028570375613692243445803699002064812340409454218223061104640058642712941618208467570122638012581949184936731091038251928017982444685545482217611014670850832623373764484085470387232151272767668133244381240932700561875063041023592375459085797916080523714250652123969382892573690841418509911099806904545732964844350916464572063568915790246142315488937881112252011032186770232545723093582841910823521684579378158996952706637668537427535283692200548249557294294779426315128013717294671208313391050077659145976359556188682249752965826970020686740346595921388131906180810378141803104)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [421295371660583841110498468822621220774467539645204920611829626443,231609027349945109346679006503399935529992683907398528465073839486411443680845,51427534974989332760370920661552353827350593864776094445745775,28272586346428846355795777161059562442625329692360313054197213122628040305,696981371100481597020858298937996603209330,277154422952948685914143639314405406323,309521760131561157966476917,3783299521305122719464814524023,305895129976396709213681272,3644649027093734699704593593979,51428148107911189660749933181795679628628839807660597597091454,51427657673416229029362365492394022771821300163086648589170309,51428123617914089160659128295500560421967937771701542875051659,153191099832931885530608343839519910532751585715541332730061092778550277500915356170073740,51427534974989332760370922656124583584770060315903148258768525,6277841126977322868477475450397975886007269433856708851343,51428246235516290194456230109238135370287126749136625673352848,2446396823281625134151064532625,2297839182273552999923379877522,6277862079064438810599797906947436873454371994501782091411,421300192474692671376863596164820196289234660385726025233759385238,421299991999890702975915957692706473392508084592219657889039791771,51428221697634551699132646767914269857872468135502061654783648,1677075682668208464557948565369922405447335,3050435381382128947448821462696,51427755753132306126292592917766949208727514226597016320095913,6277775265501627534224966144546457955944587809674421876395,309522350283216752083875501,51428221688655085639371579238470830245663625262736012110739121,51428221658717685921879402273741565000017537706916997852575411,2934906125612277963076853394352077609976868035518776708070428805613698304669267636,421299991901787043117673041244360414482589073259626311270505133749,84416119937478124540857959035077736120,421296175129668836368841065985111212748385681755502354866543802041,1897341152050750335767994421275853002791153378649132494488024506584083217551472314,15879894682247908578615962564625280323972904635,1897341152050750335767994421275852271861754517063324237242843189822772831096649405,85080896392775852466333774888106899137,2535592584787124941598073861827,51428000952409344194216207783208823770033381591405017519371973,6277832147510906273708033095511784287024314647305356850887,421299992220591014409890576884226160255580760438787975649430877898,3109815400085126236027799713483,82577259725464070611866664132920803250098914464877550205073518902382964257909554372794607640830260941,10714353051370083487823651968057269774513268103597839762393370537205013516107263746822923334170331,114018988894219867024721383647736610377050725475386062970970695293910511891608954780553806368606140130,1222348914210026228886448421718797056507477492959877915318999160095957338064754736793354155748,842228242225240834337221505867264547716690290892573295998568712445034728057350218072663250799964422682347,272037975092747905303885552,51428270719527079809633693725016811333654019035134186501715702,2505862675569754654075947464439,28272909954657347928665737272250879400140422043607834251617647861764994809,51428123567030448913571749045362256098332249429404886662133498,307104349664727064778847996,32027367228485485311746,51428123576009914839528345383621956861326782666280767170295558,304684727750620068489148167,37192095212952838649614,37488252056425285596944,24503517949301797123170526361597714,51427657673417325780011229228440123498445949009505512706029331,2535592586705766480247299553044,51427927416580684005754475515202481621751279467673127669217045,37488324131624394471190,6277802215958667201816519481664934147855605345491935835928,3451282952243811938983430348271247101741247956657596960180253440096034,3451282949230484311007459237703259524646162363783344952041427529119531,3451243454911176409490881052878802376862814592625718703443682266461996,421294367030043088690864095747432830411463595404716444525729691437,51427535037847056724958996062919046681086864673427277003110190,2693845784153945568554172954416,85080734004695224972547160525899839283,290170532924155007509903160,3050424504739119251528302049085,640636995796156799083492636087792111774863978536685629764830634738566153105957737465686555959203335714625,470404441390483348454933410627424606931028759686832007257810629645528613150823504814897522566194046832903823986997062,23204334446100956482164211436697416,2832481768008691151386056275786,15254224201504523285520718379136858,421297380333115218143881397731158599254680244464037108180858451912,15254224201504523285520718379136970,127329320205202200216847266226799171655855609693000587545407179132063145835776227151362003,6277775265501627534224965901068402566815258046707516323800,51427633153479536380890201114902602179295387289085412176574428,37635519740046482913245,421299991975334844399096111771081080660802516860602972319474005982,1897365582245613793729989199971558196903205480843552997204743192093790420591458303]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 10080353390832099646637771785312210892842940869339061711110682434205329060453563211204774222225387165467658443811955470358976935901743838995360068560739020714117574416529461467122051480836882463127571715612493427715881017266658956344365321814379302417981166724715138488298545305654395494723975699890276022501197615658326326462544274270871531689918425102180876136701891220322042095371909922172170584433589365303466700362810552473290364036559406862064630589014765260019198602622619203083258441181516939183749643640391701470411442545280040774319272495695700975608975814450277858473453965162309294496710559337295222125195392836390645816819284517284854095670775526040822270380311574717049094739081854528621903048511514401116301434071319491302266135069583997420890034380125980643365175667003295682730817429948846418439031423458122045830983260612893693478822790388459453902589660349268275466996366805357781614836710690198073723185192725807786700526435111820571120272598295861873682677255696073157802530749343739051588781921879900682204040764094176029242567937605509688280552648635463931046539771935161650877712163181451315117862900373325896111061605496628756545736831388569229897528208456510054760688016424264296929792795828655545294549493129624652624752743922002923478869481287117132693048494361701659220432750358274777311401755151271894074599370678987174136949587444046216681063614248780014703204165402636220465143209122834501141535590301800505517365060262074693152092185774694833767604489931353758021598570273919335294409283797873663347814735124358934017349569753923927830489881538410196239896268237624484676307892630767287461690973367411242187939303719940467929157083711461493718940164158349890020913756063366693788706278855307262894453476787404115987903017252300001524551260725895910293525216607394773429679077178115313833636706029150546649312225491217127093598874064512910878860947759729092772984298603118061391245032926381903688193863731506748544444038745627075569527484268595158848363713044760224844599552175604123629076695228574012294429399383727867950932247993696970449604024473887589236495478082892331278918170655120588449447899602378054789205625475475844835126448736563486822056378463365436579843859790119926360158117876658532613517797878976438822736922403054905441149867754355301545305293846223698442538037695992844532083176247913192421293082409003237879843930799896445817236483565510099066352328866760431029073888860942841829678954811077657617045488779666220511700155885692272147248045237767995845641384557561979204722980335232645122929749523266935187815411455819801872832865780015665323012554327294268499018246070547660716938774180099026630479265392926955878277657529324888736816601815499982325211041426474284763943046179706252971796693637405185972216604426761378347861722855841694759007974675686874893198433953475406525696669681038728106056802145308088349596080208611053091527390172943772244833636802980062286236929140909658539796403854031512690044030874075955914315468056422337640415897276240990847712259780682385965159479342257952006164882282057677023544101888408589641759156005129179568975421654847224496982759453354420513315302053525373153382076896324722737528039583699722753)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51427731245178831758965848940858420232563985772044088776079457,1307904425216074644509723140631990939271639172802470674120284489404895577851091739822988966047,51428123552060286527332271791330428410670036354784564004272298,3451251684643919665163588182927896443823534570041967316794239557580971,6277820174889493258951327170895913232187632388815705094317,51428246151695882736433544453713402867338215379110350711863471,2693815559385141724338364528817,421299188138477867231905970514578869540208938261189301181802100914,168832158646351549402378044541425924276,2228553225847373309856448690357,19960040336370803166665012697938102,51428246151695882736433544453713402867338215379075150233647290,3451291176752682363919266579782207048001410337878244159120286258313576,46051902869237133392298357589816544722372283857175454965606437773927954818,15543018717599746750611410299091781811091805279549746029047441416366179778503679850884,2109703728963943103045894257029,51427731245178830777711281469089495968730687870632374540974470,51428123608934623859123397516098307621973516168979784534342023,421300192474692671376863596164820196289234660384663063569634703753,3451261558474928836816291048870470262212353310532838191372628881848714,1383032501771352640569909354290067425671565,1742414546169283596416676143470514222938511,51428074512203345130951214124581609335847919548985305306937746,421294366907443445421592987078765068219633029602838741547377670550,51428221703620862405640025120876562932678363384012761350814103,84416120086082913803378940003683940761,3763492480381408793662777604507,421299992073462461558668630198627749050457180013689673538184952223,51427755753133402653934004668506818519994980346532265377151392,2387028893689268060276178303394,10385851615280202795499763614628260,3451251684643502826376472661152975131761189134237898859240723607468454,766338758946249089618397888335506750703422354010585514,249915310332807878777754334330743437742,20446481439913021961951501958920623,25560134954496798839619938706068196467786026872364212293520366966137035883254230694320,134473137432189878814663859401898616084761615448497,3451243452098838666621375734962630426731723321374044168373901899086264,28272586385925977535507643852475116494663385998587524011959108279626643898,766329988464554142361446062566706293450267039498516927,3451268139688879867034676410213654569137935257925262870525375767591402,3451292827078985697924380172226928288319179727312157825058259655211501,421295371660631731596061319422139002718640157167099738277715130869,15173054942963587651723008739850742,2085256126535142825075715887731517566306777139790627335534690364045142645191455969011931453297093340218313379372642916059872339376639]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2816592848394621093088161180769860914617965194981297864165830643572241348986629943278872004041672385431011223341144665263631371226093662917247955418191297924698116095236139514432739221460608783755614634569809722585626376702607049982256155019757377706336572407722515718260225056088122059019763707739518970260961899318645960425750485518160774339039137118251666312331293938547403026889211276976761147624124740860011809676508372092939396772323803745731591534959680975960246859253464009664300209294353529214775487130123116437237176263149335511654522609293665204944840642712397993427829942602456327499460076752942411614250624093706383639357665889339205539055143186945692429300665587959117579900839055764298414628336683386270050064310214275056391321869535832852163855800934863504953732857233427461270418532922296867658613704593665002446763392099448780121278474455327413441644550964631470896852486517793828445572532566059799242531826846517189146552867265898255624261954392373212427571649554452124459934445735787943343340756076081475408888242976759651928239762118699546566901429640915529462540129070184237504734551667099834899133441143902444969071252743435516728131564496254773812134091208137539037007454438385232896472301059429388557202621533315179513335184356578395649689395855019721495284296471995841303175143262225942489666049953098659474699109755593043274538036610765797538263177672854557618408986009109825307555734555851370080233647045828273812483511607759611275651501028472038435478374486321402857967561004002188424279069881824541902220802068558266869076535650439851771476830564329886890921137301171055827308792935082975134836749204183194089021320406627765093256280191007149965824697761245383705216996085854106750835736127882168207084161024034392682230740024760604058103662537735310062582386188015059387713110041559885575680812418204447078245652652341434613740599333466721203972676971467983224256723765082568575256358117633454294175270491265835645696553769447003285344797267634084780111630153462074347925040207837343916838486710338416117360273858418134525959926975163329794165928392780798384281492659103631930813258287122995935213041732175123217223255718518497053524685557755353790385285771753107824439763942789555819128590254369593583065540547804689976673646210436655311563482392204856246524704364006656746109915182417349466567117683144847942960712988728515531011528748745032579441950431986574908241924196419451878197612678318825239446061318525832387228438855410489594559655593631689864397269193037536980601596783013189006858428335013176549180918139262335478647902738225148736337556156412612687698648200955147794134735187154424100592961061360556235005962716717496470769959372591010083399892023074292369319782051015412050225586770741477061058948139814666015966498952559024496022942415923581063782986426736463259805904576660767848153502629492362038995915200934721485853512130372717386121955051157003304579892839685886549844182205524379507711360171977659891463994665361153327947640)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [25560134954496798839619938706141783196530809005107269396042554893896721109984732265018,2287990063768978781201242536508,2268127412109898494097364924998,3451243450491802533666842302696696966455650736516654314695418164034218,231609027349945109346703541401119782219630561303689412342471015605072873929388,51427534974989332760370920661552314213269336354113612608912096,37192905966452840250082,421300192818097398574772535373911453820021224504896516166677609187,421300192818085425953359520617205529233871612714399494767285549796,232139881090439204602034917,3451264850890285943379279253465190837002943624548621856083239490566887,421300393685355924103910231808349477611877896327837342371394370280,421299991901805002048632902850359287452417371901289244763310275305,51427731251165141484218659822051789043536583119143074237004523,6277847113287672542153915501214749858716250686964337228526,299847992139194518105275119,51427534974989332760370920662201460259309647281579421863262960,51428221643751907862145956140138184067669445867151473293671153,421299992220546115616618263253836582220457264408241450078411438834,51427534974989332760370920661552304304912138507384289867610867,307095494705136548119100148,6277865072219792064288974469273141174683429236359329921781,28272707728725454683079754186028991888305799472349253431149160533362752246,3451281305333085650560568081683566595222252027236985416373047559207671,37487243005999187540728,1263255766827695813455123735332400299162361,3451243450491851576518401490621855775482203767567566313202530641001210,51428221631771978940944544919622579493894073955031794238896891,28272963859737324392806602548485994185360848669450992891895771613139057404,421299991901775067937472500629514369130594885171551406866948176637,51428221697628704220712361316798821740922503103747770557938431,3451243452299705916167073303678745577295802057807548769211661665188608,421294367250806256386989455250671537039717629530401193499617934082,51427731233202190235193864780139849685828927595306921334422275,127328409542104593243098580307544879858944346514210409750748853617941584219195207522368260,51428221703615014927219739669761114815728398352258470253968133,421299992073414566687575006102020588416823472841496413981595941638,249915310332793356762895686434809461511,51428270671624536590655278187265896707914739594744358828784392,51427534974989332760370920661552363730870908129759914664147722,421294366515112613972958582059437044872358852775675742046976752395,4129911850349087022102288153358,3451281305333208360964105517613293673871064740051708870828087261444879,421299992220591012946917068591483799418518308622605280326131661585,2060125676673878196547737533202,305894244352561382026787603,1350356085163719202332302585359295573310229,28272896459870655878676997893771654278290090627061164877548698022146489111,2436487257452710204885502114584,51427535040843135259898755810214049637906493539301846531980057,421296978598670004275630354005213361852937151238220036303700114202,51427534974989332760370920661552314213269336714548918699178779,3451243452098838666621375734962630426731782757003630123913795425549087,2466248593722326672720104012576,151547245704065414925331941550103608097,3109858921414632362676747090722,51428197111838575027990076986608534058653856181105042035522339,51427534974989332760370922656124583581143282857065857804417828,124962604430918696984994641409408940837,28272963858093226176092113903422195634892555739076746747107327729594546987,3451291182378338757563602531019933981001896167983994452257092715068204,15254224201504523285520718379137837,25317301369206372099577101553498072957505319066622265247465830074551986918148363008821,2379064290318773863891188995024987778873108568954563333110023270085730560386546488,421300192474692671376863596164820196289234660385671878685480106824,6277775265501627534224965901127832151181693520943036775251,150207160466381496892797959378038783966660973992610643526539056316967397756698630476577646,421300192474692671376863596164820196289234660385509749095673379810,51428246151695882736433544453713402867338215379090540175047652,33832327020623619678736352684719083,4697654128797868538658171414235844207918321374459661628683560530253314755566579806315588685656758696213986299,684580922234662698478512752994293699643791609064280866932241972223]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 13631467316158418036407630447084601210518203829846740359721127333270792956175984732971176004338718446520024404039579665664706560990983248627367701924449643968319479354135042796963552503007132396607114719341563002561470551531286972158330470183952483010051676502292066163539618835383632108398719631098111280207283641427155856065888439947729780657192725377280445803133735989882477334640340389177619837767259332100354250180867377233063348041700915485625912472657702593040321094495164413892605091956733886518475689744690945044505316465055580768622401478047518181747137795047726336257501047222888832635532897991679224932045244656579367292991989303008883653762718130134601270195223751500143818820797817104001984064172566132958729576889757558388053590810837740117792678981950524506906259576572404144617018329573298655785102194001763505984600841422693037718259236118497247353997817686112760257211969584761023150414554898483109206790914519522322253069524890960423302540800008978702191920979667926727169180412888559586618497047580051730655641673892266499436750825123081576874862227831290935465097968096241419805263014845848726893767650941742111779062787524327901001355409736120821307485680073404514635692308725615369069285140624828690293815409974736933351361767720876013697512755411593058345043343880337216527736639239323736631358248244479391924778230921713618921363374831530752769368046117805440107986370363387308888948367833739404918714294066623115287792548859142511597175201821969961306750004379901585445860236522748924944216016790201030209238375594298018591761610199924826283781255601211886724507711072842597161782211593329316006890231794971494986608802395444053437614120371462507895905486523194204448041412916713574316123290935326252763700336701664972342793035058972132519309038652430143781871481543795634476776658980257642430920535640527210163999951370448251737328738709177192996575097190314705729022926600801287082807006834396328304384271411245853030709440358072951225404545727525279853246066063601712898693033049225110365980611648892140213461461354520932872942998315089135537953440494006207772774639710404387549955636867356365781958198351299103670099104049920184625950057038532613849105066606459725268588104799731604631194036087626991171855503374574876307450651877517267294284849099181261545058415131097951255419325081567965367997466933726386851166647672555794256221293739087136022130755538556556708438449111491701081348656215107446090033412689256195440579121631544947712863029640025057540013070272610255423262063292018996572793407517564677280833635113746077687209866339543736859793274206191470294205906059042712673023955222805750571867160670168463684182200693425732107421533302817850882095676831270542488159754590711554241701018986843539194578723522166560692660492984283043681234394282921427537173885261070608418479884810406609962889441016470399241580339874615079558246636310385197424710183427046454569983980706984936611512381017575624593474218146197610110400982289656411121344077130005657428500950909062670525710600657666433369996388595478046169977231563659367927910369455566743383366159266087949264693054737136296046831704264414412298990898490169232501)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451278012716419965673877936101833958192517808546040609252841151020062,51428221631774901944219206725458986863559506521071106103983137,6277862079064438810599797906947436873454371994499902880895,151547245704061785048747971907218455681,157531286753413244287170806126264892546,6277859085909085556910621425830620913552932945453988985988,766340952269320527250516520989924425268505128499330181,766340951198705085972775193859127719287353036099566738,3723878399419406489255348452539,3451243454710505313387007306773436916587356110474745198990009193217230,124297747271917352555730838701138885840,28337333719231024774354,51428221688650701134459586529716219191165476413677044313111763,766329988464554142361446032845263247265060735564397787,51427534974989332760370920661552304304900331167892297604906204,3451243454710112982555558672362969746892978958741257757796677821873391,3451281303725338436683013649967111703979549726600943598201664452181252,1897367392380431659184734858059847708023224946101129944034008655000029579979930953,421295170793304362032252527533281630235338408071687094615338663245,1897367392380431659184734858059847708023224946100724097771529335930706651094334870,231612230515189411521574079353008753420803826428350685356189860543781999492535,1897367392380431659184734858059847708023224946101129944092037979785251717813386703,28272896440117972473307247820530579079000471360314936892732037283085073875,231611567637446430903092017113636618489794805802596603768984513528994661416404,421298987369337967337777458973704290655721524166977872364551028188,1043085769706700175001687958080786603792759388386345052563765133621019372497208942996479032803,95279472518931715047864829441804421203151217537881301669627860755965876130074597027177727370023281244159054152091704836586674171423822331391]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 48231144474497429870589806215834821345871525912688550714889494620339305327724008867485586674342929465140214594296021512154470842963776348053580767792755141648429275929726414909033959193963402179683946176854923385797864002643902859444942289277954617570858168201743380510648741872161827319138530831460539632536028169237997069324728358210043587518459336339514111986538380034889323355790607752588499726901097947695382447294710449596701889307273020816950486121429541912097924729569106026126257210067396577525456355159021607850118963859609618582403160797080367272311123070982959495922371866656709939544313599327301172764393386272561579172540807750885778536723165726294218824764708416392495222555694184510492740655608902823408996367741662314817057561687733061420655642274805178260234757807787301445157127903042933518334179076839660066063144371922340439890798571347067195936774432809656057163489396537701203014344131847085615031116506064549991463592199149649384786190104444845460800993619638430787648795702926065697254013720768955198031474235618318658743660562095204323450345545236569848815433846822582278430282765629327872102811467050823933275540190027145631346657980926379463922243279729090721351172280871161045324064336454857285517803673931122742164263105183330161476845292892282789892452757127442611718774102080873776681357292733934004707884393668258923647761168010559397498977770822823039129206495936160225607760136071426670796883174974497787683275468175795209417412693831600430214842640730022451030975089512096075843005996102284826395853093894217364176813271875867988191534656213429041648101432104419312854052711121337054471630300258109625733086599722932076907660840963585647203415730039338751231849642251176150759711903603381588358248450807380982457174221102790248651992352162272328063227687387660199477094908768492344107635155089304903752680473742998645245485858278745467079389697298111576398340572568351163257818646830387634700396018463042941981577508726526326802593780302626405360303243243061724108761995492103868869536244994831249815843972445664860514599798365431947187358775330595220624350373283675529515629875939322298921340007545230094651968441234424933350267998123408826303941919846915789013505218703236322383226968037700133575863585979895187376346004965090467575343514085881948164726646631275843250838370313282485663132392392441767418710500455270528734432275092239397591186576272475662621679184291037881131780916959959580490219403817213340271387784633741467302184753274070912592898016476974613564612518207906251796066559799552375132741642397272634546986359440698080740333234724364488558498629149757213504158334055116115982428256465043100165224006759589837946062370246637393177783310932499334278439203495882067588108733128898398079382426215758615247551332821301527918269990094817854148914068453428002341635186428408700111788753140887906799876656774011482028)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [10304583298561663656052465455250974,6204278350419149830394709666726815410367036020671150603926,421298987271159477134156939693250940417282767846973993344763707154,6277775274270815769619148387739561315099573675044510121750,421298987271159477134156939693250940417282768584843756293145771844,766329988464554142361446032845263247265056347987033960,3451281303725338436683013649967111703898380367710753004912751166865294,10714353051370083487823651968057269774513268103595646483966966815662695262634535136711086300741541,35450820518420060950701589122304769835492794061434816395593660727047765977,35450820518420060950701589122304769835492794061434816100319637164599656422,421294366515112613972958582059436558035102399723567925146485211113,20446481439912136229928593209114603,35450820518420060950701589122304769835492794061477129242002030517191720945,352006266977175238109521729174490778018011106581557324730609419323566669929719391310846482786747275188113829728857846972306278561153843179788589313052410608871394590719]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3748538487068980761790022358084985407016543922502864856751311849066079066159432052493411612681357857228060177801386415059897544040127077765593169945291801871297330658723802366917533260797345131674056943463002922989689777579883569901199039428440971596144359559368722834875795222931145993585766389996606076698517924848566444885792429529525954501533809040442300784558611487254692736342763026796428567560355978916694731895716081388225505099282920742822956668942813464254561902723069618877004764861081698132672788671942291502931817080851235460896219978087777866467396172275244148423438252512258787230791793702917712231849506166026249228799640983653843896895021786237566319232441449596902054206118952347459783144159824958591487806620918605738336090917060350341587829585617184622110860051151301927472557400014750755714306577845766243272348746072454478842178858623125760726163105483110727707368761609721227017516182496604161348009668245469995012118270608322084880451808056138439967231585097218836791155780109969855209823131680686938696981962667147212096601552865628024049614616375072670105188709805024249602631818663034739763418473143421833342918011468212828094404176647695602901860424610284438103163162553211158393752969945108617168939260523285149825497630558696956853611326520270736043917994725018137559522733992458970893784969429223864696743375261352012086259358926000233904720253675483335528733016855378369885161310652136856201401187768401176100926403606963141565588428637368906465411294665474927205002852578608380567925467069476040590644572462680667949053563093960404328977604585163937571158966554945525677432121317594590531932076363997360875663666719094860671918801455813973934773727280447105109519283671817877354096708463283376469881893619654152702504781188244669217347339030308947677107064813289001113984337132223674174200893612716701878081108517612411202858294319068422081372724081286432338235924757495547889388107319052211887024879175607378319888261522488313373768313848832608791961012338932910754186064604399786273576127342665979188417431334132171025408398095024233929759153576559286752006323963100195047038241856382694899482855692497798326277580276251665840513815450538441540854917277789668618485352590192832112000758194768014853466013240374665681651037904782204918909670641212323578291744447967803336785316208769164484561128150100801462437685873854090346443567190774985069230985250520852250691895762661878845523570522529934437002542027565766122767060888982738084653375661959688883736722537316828941183680235552493343949074228090035163341315165087681284348990546400170331470676460914979950394078180948699237763186783451372759756046111929570053077036252911467459020568500861357976831313800929885933613913493293031253488081531761003249900698859076300475241639027392964529669712201562972357149590372)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [163514841351775775617445062872111366405,6277775265501627534224965901068396521594278685027870196023,299847992139194520521195832,421294366515112613972958592954454717912187915605789165903045476665,51427534974989332760370920661552304304909038067132682967728469,2476107384224474260752938385750,18499419641609104620208491859722590,51428197111838575027990076986608534057444339543427427346071904,6277775265501627534224965901068396521595269501137026728290,51427534974989332760370922656124583578725431217825604338729338,33131833708045197982220494615633953077377974621119350150707670672791978363,766329988464554142361446032851309647322681951527551358,51427535022881279958690550180513313991654274912912498822136191,6277775265501627534224965901068396521595719966651000832385,421294366515112613972958592954454717912187914424350853061183324554,421299188138415009507941382438512483112130525266982303572325089683,6277859087372059065203363786637961922322930403687028507028,287751944694438015379030421,272038565460624654140490134,6277847113288609195230990208892730620577606801955560374679,421294366711284016921554655146805472013149819503667470212525212056,421294367030090980638062415376951791371630316937349747176216215962,696982702843971594964000974377687752786331,421297179686637819242988582935018169069350530650250046692016963996,276871021932010805803467165,51427633153482824937985604411527129257233129509206497453949348,51427657673408190235111935513474712379333942750515260506259879,6277775265501627534225630920803627244570214703666537185705,51427534974989332760370920661552304304909480752957256931492266,51427534974989332760370920661552304304909481329514766258160043,51427534974989332760370920661552304304909480789021238322545068,51427534974989332760370920661552304304897674512475508967981485,51427534974989332760370920661552304304900330843622127438447022,51427534974989332760370920661552304304909481329505970165137839,42186924915034417671334894306941410468999662822852900996307321147698201008,289508495679636917405283258298880829195617589103431755779985831630982034801073,345595288903961949563575454162464034562045237925990122188034947679602926174642,33352689591142496023418406803226817889862242724365866066834145711653175731,231609027349945109346679006503399935530003984130482183949863503428715411685812,3451287885743567721507182269860181469412181758473339975304438070133173,42186924915034417671334894306941410468999662832762466086848051319653286326,6277775265501627534224965901068396521594278707018102751673,573436176832879526413527125485267554688208374231327932016285632215271312543105619461208609181854979998139,28272586346428846355795777892211859858527382850076270151977730074945536479,28272586346428846355795777892211859858527382850060553673600882126645117411,28272963839984640349906734488157548616842868537702747847212513830373868009,28272586346428846355795777892211859858527382850060548360938588898294252026,28098268236136853486104199655704633491562949869077033163944318175979432972398441097662329358970529511123405585935677001974271]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 129287454011502809507697375120414418993145014239220486485514152807976269798992943205364287147677686179273528651184334040680225730446388827926084862272564998988465099275728999479055015883344024203410493374350193882177566451031472274839422138978659707849740569988230048761920620601837543160474880292396025839058728575572739551862563605489564569715316145103243787751780915856821422863796105102465627143355174999993699352931569156786169472095174564849595012361429414312586518445503428006575334208047029643226447521943475096715151203856340937565790577294196998478886824701246525815159402948487256334698080125892167231932689771727886093398227582868852657340058922817224154558901834353621954461527311509643839872889625126818115069525535441230144283787842712501235710555727540540351574660461176869842886531838035501470676048040685670273627230567146294520437235658139089534106378619575207624814965013782373894415899113039718034087504482019271137323234388458017611032436786566702318375324150243841982829987253473700924129801592154177785464024464043004339654812353876069309267559724317781085956882222245245865896299584588363653518827047823686580176271196358211378349125299148761739459550886784841425363655210591146714885967477750866012017949553405162437392205473556635804243348900642712923985464064277604894037115816860128646039932837822672281693918988687772519398728332927176536358002060548610736710473762663068995364835079505600024219658484864903206874653949577690858922761965137512703963497093642820234003916329358883778570155145134245295003146966261181218736512437277141399306598305521240870188076545547136942625693544355911580248184325896205034821134175228180743818855142115179840814858811360664726078738358979631688614279864266887216469864480129763382847528397306748925070844351493012937889338947487459519125158378388131764524454853123990132529047545081038475367280002582029218953079465334404746610785039045613751864269527988562530257698286425070745496527842173242493493648921796903490508799859715253969235388717088961321006219430262267985229192532350204975248951508413972386896325024522901080454002110655358399352994285620117976258524311079435356391082765569043332238357600123162497639096946289001559470045815085839425682223743503191643575807862137662943488304858052217101414566180370005147491485957011514703648949446882785438010524001482448280243977269757668608796594248751661887915089853663903662213367031459456145136728052688765288452497125706073987633018832640162546354848674997472943253570875430969350871526954914235346699618678260900200963720847949238684886103798685137792859866086316764214944037317483860165086107962296627619766974287219374086793244047869598842224608125009745472775600997172272978981195788104527417350953278914679488694663346631950381124085027195836140238760388089022051547757496496933232364382165967272664619637092562311252633220775484511004487721979094248484795772750879316781302019131356694400331624332344048989382382894256610392807640138264539074102342767253)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [51427534974989332760370922656124633107207335009497894131876517,6277775265501627534224965901068396521594242643036711699379,2287990063768978781193726247860,696982703249649508478309608528087606543286,696981374102783318449663096014815036490681,6277844120132319288464739020068212455768626449206675260346,6277775265501627534224966063416819541337905907177230713787,6277856092753732303221444944654362067559123479402160341948,6277775265501627534224965901117928630867410333608308917181,6277784257025254214681209397137464396816141298229249852350,6277775265501627534224965901068396521595701804916590265280,6277775265501627534224965901068396521595269474746868450241,6277814190041760259865716569439900878108566573439308284870,51427534974989332760370920661552304304912138507384289867613131,6277790243336317555761475270906840035897657092909292602316,28272761645327779109587170179346125257419440744913696283152006838572303314,28272586346428846355795778257587269191253112391089123199795395337596978142,3451289533659341278720273994300460428551125287380013237543303829013471,231609027349945109346679006503399935530003984130601038284220523064365673628642,766329988464554142361446032852518573142296554395419624,70000434656567639736836554087455993896224556687973300036810421929999903698830823592356712438746596351]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1511180803065651417175097154708959436372465747475695555047055965560112425844568013970393164511005680879894768616989110084387163252996984611628021122394214507549345110833879115681684370935488086817485043847946300079414883621666540335525160876829552806215048253933588456027506675352079571087050492976293303653364341734635882278002521184997580195334516791798727830649040451606265015524556113139594884780175759361207413308972898819823519265368368206710776848858145510749388828418008346170575372239240715339613935199592044746810303074444008562746526455455003085595328175128070013368250000742547534515005873768895580856723248624923596582949029405817427805801198860678544476273552872540857653756480261825231426253340072349912538091704478561678303454087572634603574780750901949128957733946026574581801909552249088181975736266357319656857682040602399993696708601234854657455424557704595750556121128954941273991568952488186028885564601162392135421102353241782827939970694434031896036761206162806085522067735567968844846828906551136391481471398054930153520810739617110662298428611558009420409225545501076649330678840310213395967004782237121756110676932108429359239943723605002326999346642388270122014773173193361304707913908657598886173225110594203631334005272744900362628187969026611394674903672649475491823836897390335688858802217130272725928432222439322371312886096062236997071975701918277718003727825976794230043029257917388860859260146447571292953677419877911047194997378042020336650355564934609129892292061583333806367233111842089824704465283288643805803572833528518080685733494099129202944112700680933750742960645849342736330346489592194788573698252444845465951328116523791005621383415736161105682445418504916026846838775117066938431602947202499936883083799775008186719459504461206833243822145011322289226986173730613914182396934772006861364618824360209662752872958789632210965602764420078815336038519221719401730206164469621907456661635529381694459878940630138466658919434790525958913799160853576997520485305804866426483243013793401376649245701198153305928744111424993117294089369435720938737376618700687329853072541128366962998036166626684240830936389930015816878524051729651128734136646373483158470070894016299252653526888014781595226898649301118025702406848112402093804969066933945065808918766224692960739395588024511286964704690382364028365465875371046855277675902999870222593423422010932024857893228282221378677162005281929112401182604235991163750913018943126722546023425908222671136120903261025317020078296158351843466432118489660425135624558358027273834490148507666282498664520173934778016253955625219117544006960754213122397755290828511232696806245684467258429821014688838634952885733573955741690774224559733764726130602798311875855840994000750131324623280813931770854770791773854432884430066037636086995080019830295842927901398417305361012096340708193592607316209799545992)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93546141169989519331231205181306548738388990903436]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 141 s26 17408 (Replay.Compact.unpack 141 17408 1518538003296941905618932688795695590636641371506368569163662774422199410569895489811081298938623715986514423149869130188835469782092484036539329107660899900237810122429017045455820639152294355813824344218146516057466772116667271441974605566235728165542255858862639441017244200447716306651201014557985800633047963648963583214674277575573846761629554355815581224387577084800538507882883746468777259856555561553790047327483574601657742706806323817123163368881677736447734595191899286569074946834550672037245235609026672383903816233880059941060026999372307948072644438239003671538792206293568064063250356028191506870638651520433862905410177227340028345682276719246801343923029388080219481657018162661177816018562907975050117186556210126703917646455479999970986)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089291236088764750488457796207695466401721632789320497572273930301865984 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17548
  rw [show get s27 17548 = 115792089291236088764750488457796207695466401721632789320497572273930301865984 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have bit11 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089291236088764750488457796207695466401721632789320497572273930301865984 : Nat).testBit i → i=40 ∨ i=45 ∨ i=153 ∨ i=157 ∨ i=169 ∨ i=178 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=225 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089291236088764750488457796207695466401721632789320497572273930301865984 : Nat) < 2^k := lt_of_lt_of_le (show (115792089291236088764750488457796207695466401721632789320497572273930301865984 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089291236088764750488457796207695466401721632789320497572273930301865984 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=153 ∨ i.val=157 ∨ i.val=169 ∨ i.val=178 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=225 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
