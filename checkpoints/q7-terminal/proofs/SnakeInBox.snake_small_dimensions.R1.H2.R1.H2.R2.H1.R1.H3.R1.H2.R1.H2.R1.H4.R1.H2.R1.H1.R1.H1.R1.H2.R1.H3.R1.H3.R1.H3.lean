import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348900355) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 7231862348606289805445)))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 95117487743109) (leaf 112711552868493)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 26939175837705))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)))))) (.fork (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (.fork (leaf 46730922074131) (leaf 29139004465171)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190509587) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (.fork (leaf 117108257235091) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957683957892) (.fork (leaf 7822230220957885309060) (leaf 1237015)))) (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118208171548823))) (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 18143619768329) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107194376)) (.fork (leaf 119307817394313) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (.fork (leaf 32437539397651) (leaf 50029725442067))))) (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738707987) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 8043492070650799079562)))))) (.fork (.fork (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 51129237069845))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (leaf 122606352326811)) (.fork (leaf 105014166282391) (.fork (leaf 122606218076303) (leaf 122606218043535)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022470673))))) (.fork (.fork (.fork (leaf 53328528793629) (leaf 18144022437905)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 18143888220177)))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53328528744465) (.fork (leaf 106113677910169) (leaf 123705863954585)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677861009))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 21442960056323) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371))))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (.fork (leaf 98417767637123) (leaf 124806046703747)))) (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528357404707) (.fork (leaf 55528894275619) (leaf 29140078370853)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 95119098552483) (leaf 125905424130211))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 30239321546787) (leaf 56628540153895)) (.fork (leaf 30239724199971) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))))) (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 127005338443943)) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 128105521160357))))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (leaf 58826892337187))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (leaf 129205167055019) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 59926403964965) (leaf 59926403964941))) (.fork (.fork (leaf 33538393350181) (leaf 26941055082509)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130304007577771) (.fork (leaf 130303739125925) (leaf 130303739125901)))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510351) (.fork (leaf 105015105872015) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 62125695672361) (leaf 62125695672337))) (.fork (.fork (leaf 62125695639569) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 132503030849705) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132503030800529) (leaf 132504104607889)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437923))))) (.fork (.fork (.fork (leaf 63225878437907) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 6863008549520194945170) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 31339772715033)) (.fork (leaf 31339638497305) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 105015911276715) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 33539064438813))) (.fork (.fork (leaf 33538661785629) (leaf 1564735)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591)))))) (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 106115691405487) (leaf 106115691405471))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015911243935)))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (.fork (leaf 9371806279240076607646) (leaf 1581121)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691323553) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))) (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (.fork (leaf 1613893) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55531042021381)))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933166964805) (leaf 57729259987013))) (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772278987))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 114912724082885) (leaf 121510062301387)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912724066449)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510599237829))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 136903762043033)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555816989) (.fork (leaf 51133398294557) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 139103322218715)) (.fork (leaf 139103053766869) (.fork (leaf 139103322218709) (leaf 139103322218701)))) (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161)))))) (.fork (.fork (.fork (.fork (leaf 70925010329693) (leaf 53332690051105)) (.fork (leaf 70925010329681) (leaf 70925010313305))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179297) (leaf 123709890961569)))) (.fork (.fork (leaf 123709890896033) (leaf 123709622460577)) (.fork (leaf 9445746397716005191888) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 8634112179769926238370))))) (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 130307766132901) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))) (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808365639) (.fork (leaf 61029808136231) (leaf 108203214782563847118798886))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 62129454227529)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 139104396091627) (.fork (leaf 139104127639781) (leaf 139104127639725)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 8855504637150434525356) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 110620845065368920025317422)))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 62129856946225) (.fork (leaf 70926084202601) (leaf 70926084202577)))) (.fork (.fork (leaf 70926084202545) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192107217) (leaf 132507192074417))) (.fork (.fork (leaf 132507057856689) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))) (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235)))))) (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 64329148571733) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 139104664576229)))) (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (.fork (leaf 69826975260775) (leaf 69826975260759)))))) (.fork (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 139105067180253))) (.fork (.fork (leaf 139104664527069) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))))) (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 70927023743073)))) (.fork (.fork (leaf 116061638510497148659695680) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3211529) (.fork (leaf 3326217) (leaf 3178765)))))) (.fork (.fork (.fork (.fork (leaf 3195149) (leaf 3244301)) (.fork (leaf 3326221) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3375377)) (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3358995))))) (.fork (.fork (.fork (leaf 3391763) (leaf 3490067)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3375385)))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3244315) (leaf 3277083)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3408159) (leaf 3440927))))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3359011) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3260711)) (.fork (leaf 3309863) (.fork (leaf 3326247) (leaf 3408169)))))) (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3195179) (leaf 3244331))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3506477))))) (.fork (.fork (.fork (leaf 3522861) (leaf 3408175)) (.fork (leaf 3440943) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935)))) (.fork (.fork (leaf 3547567) (leaf 3195205)) (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3162439)))))) (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3424585) (leaf 3457353)) (.fork (leaf 3490121) (.fork (leaf 3162443) (leaf 3195211))))) (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3342673) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3408215) (leaf 3490139)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3293535))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3473761))))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (.fork (leaf 3539303) (leaf 3441003)))))) (.fork (.fork (.fork (.fork (leaf 3539307) (leaf 3211631)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3252619) (.fork (leaf 3449251) (leaf 3187075)))) (.fork (.fork (leaf 3219847) (leaf 3416479)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 3178881) (leaf 67)) (.fork (leaf 195) (.fork (leaf 90119) (leaf 1138695))))) (.fork (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11543085063)))))) (.fork (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (.fork (leaf 1695751) (leaf 1105999))))) (.fork (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (.fork (leaf 10603446283) (leaf 10604339230))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (.fork (leaf 647179) (leaf 1695755)))))) (.fork (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 83572547584016) (leaf 85771570872336)) (.fork (leaf 86871082516496) (.fork (leaf 94567664025616) (leaf 95667175669776)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 13892714512) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 139647641436176))))) (.fork (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 139648178307096))) (.fork (.fork (leaf 86871887822876) (leaf 94568469331996)) (.fork (leaf 95667980976156) (.fork (leaf 100066027552796) (leaf 102265050841116))))) (.fork (.fork (.fork (leaf 10469629980) (leaf 13892812828)) (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 125354795368476)))) (.fork (.fork (leaf 131951865233436) (leaf 136349911810076)) (.fork (leaf 139648446742556) (.fork (leaf 94568603549726) (leaf 95668115193886)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (.fork (leaf 131951999451166) (leaf 136350046027806))))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316)))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 139649520484396) (leaf 100067235512366))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 139649654702126) (leaf 102266795671606)))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 139650191573046) (leaf 12482895930))) (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 131953878499386))))) (.fork (.fork (.fork (leaf 136351925076026) (leaf 139650460008506)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (leaf 139653278580836)) (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 16] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 3] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 3] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)),(m.upC 25 0 [17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 24, 20] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 45, 63] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 39, 63] (by decide)),(m.upC 47 0 [45, 43, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.upC 47 1 [43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 63] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 63] (by decide)),(m.upC 55 0 [54, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 1 [60, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 0 [62, 61, 59, 55, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 1 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 1 4 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 1 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 3 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 2 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 35 2 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 1 (by decide)),(m.bitC 44 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 50 5 (by decide)),(m.bitC 52 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.bitC 63 0 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,9395605508,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,46181904453648,151735020720145,151736094461970,81369497767955,310099059052564,362875617185813,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,59379265671197,59379802542110,332092513292319,340888606314528,393665164447777,340889143185442,393666775060515,464035519238180,85771840229413,94568470122534,367281180872743,376077273894952,376077810765865,393671070552106,499224186818603,27651248172,19596021805,23354118190,27649085487,55572729905,57720213554,62015180851,53959954484,57720410165,62015377462,62015639607,57718050872,62013018169,195732667797563,230917039886396,160547220000829,178140479787070,230921334984767,195732665831488,230917037920321,459649822396482,477242008440899,477244156055620,512428528144453,459649820430406,512430675628103,477242006474824,512426378563657,398961164933269543421546571,55572861004,58794086477,63089053774,55033827407,63089119312,63089512529,63086891090,34536232497912903700564,169343313154133,239718501879894,204529832726615,459650896138328,486040249208921,521224621297754,459650894303323,486039175204956,521223547293789,450852653797470,521227842523231,486039173369952,521223545458785,21745864803,25503961189,29798928487,21206896745,56109797483,59867893869,64162861167,55570829425,32174977212080062009458,208931102888051,208930563919988,477245766996085,490440443531382,543217001664631,477245765030008,543218612277369,490439904563322,208932176760955,204533591281788,208931637792893,490441517404286,486042933760127,486042931925120,490440978436225,34536448719079703908482,244119770468483,230925091967108,244119233466501,244119231500422,512434434576519,525629111111816,512434432610441,525628574109834,543222907768971,525628572143756,244120305373325,525630184984718,521231601340559,521231599505552,552019000922257,525629646016658,516831405510803,31947657364,33021399189,31410196630,31409672343,31408623768,33021464729,31947067546,31946543259,31945494684,33020809373,33020285086,33019236511,26577834144,26576785569,22281818274,66311590051,67385331876,65774129317,65773605030,65772556455,67385397416,66311000233,66310475946,66309427371,67384742060,67384217773,67383169198,60941766831,60940718256,56645750961,302267762492004626020765874,257312835670195,257312834621620,257308539654325,556419732115638,547622564827319,547622564303032,556418657849529,556418657325242,538822176313531,279307900653756,279307900129469,279307899080894,261711418069183,261707123101888,560817778692289,547623101763778,547623101239491,560817241297092,560817240772805,279308974526662,279308974002375,279308972953800,270508584964297,270504289997002,560818852565195,556420268658892,556420268134605,556420267086030,560818315169999,560818314645712,560818313597137,552017925607634,552013630640339,379611858025047785011482837,33945864616760112255192,33946116849130403926235,35421892403824187412702,374793864665728548109258978,27451673835331179581669,309522645737434884140306662,3367337155829698736959615799527,1851340786573205404646491160354512563736808,33588581533914097254983533853282539,311907879299243541086212333,23909610725211147210990,2416152816,4026765554,6174249203,10469216500,36780085494,38390698232,40538181882,44833149180,3490025726,4026896640,7248122114,11543089412,37853958406,38390829320,41612054794,45907022092,120960507810061,129756600832270,116561923903759,116561923379472,129757137703185,120959970414866,120959969890579,129756063437076,129756062912789,411265404080406,411265403556119,391704363136410020340699416,391706724319651455163306265,391706724463775439332184346,33650680691584670011675,31289353326164871090460,33650536567599693697309,394124871286943072905269534,33945864629959086248223,191337842970912,200133935993121,186939257491746,472847183614243,481643276636452,468448598135077,226526510551334,235322603573543,222127925072168,516831944216874,503637265715499,2525699939344351588937154498860,110874169645,37635807919851809476911,379619974628471217820340529,111947714868,110337102133,111947911478,102821105975,110876397880,114094936377,29856974723800339790458176694391098,25475964284228668315065503156441405,473913975381508598435877182,494455678061052546466844992,24339961177120204072243441976840514,24339961177119318538449310005236036,2535534551182010454857556201797,22068380863841420033864592079065414,2535607095586705494856107430215,295012731600610359648588105,2060145022143449308805405741386,2476152119350389026202514690379,2436553755900015486631912182092,113021456717,82956423502,1911609144309427916660282003792,102822875473,696982703006230876627884922821027457634645,1911606725867474862646328332632,2337464144601039569515252420956,301056917940763964056211815,3050464403865959057973161628008,110339068265,5709682305685905030576451060872606052309700970,2535607092487093927558254367086,36750364204313750999408,20771653705709708026163038458679665,461828554846805749273661811,302267613945190947773813108,3050355591687630447788254073207,111410909560,84567363961,116242747770,110874038651,309521760167592166357209468,30550979072081988686207,1709784646780773366659653855012440492937601,113021522306,478750269027835068952154499,484784271504135513069195653,301058098658518453699350919,2535602256784031652815299187083,37783490022612003590542,2535602251470738818255721337232,2198811231504886504404969623953,113022505362,2535609513438380717716632736147,37783417958417406103958,2535592580064073812629827588507,170161387127468202615645079795671437729,470287788290532664729211299,2535534551182010452662828405156,105505984933,20771653705709708188292620749050280,8600633083084023788327799076557226,2535609513438380711120368800171,470277161668759962972721580,67797605706495997883648211980384342448,84567036338,3070244840157428127491185906099,2535602259293131225968621687221,233349544833914953000489398,2535602251470468586882500366776,37783417852834490388922,233350873089307347243700668,2416744297419774144189433156029,309522645683402684265075134,20771653687573164220604610439745984,2535534551181848309879687385537,3119763660248158960297195803074,85080896402656397139494066357909393861,105505788358,309521760077484981921518024,309521760077451992008266185,170161387157184808187556202357419348430,111948763599,94768894416,301056475002715806500065746,3050424501049752422387882791381,37783526058004213338583,3783299521305122734857978089944,2535602259293131203978389131737,2535534548968130914852006564314,284130628156466261864092123,159526589476767630189809071028414845404,25475964356764217491936660864537054,82956292575,2535607094258323722372988277216,2535534550886862543085429068257,83493556706,114095002083,24015492156778941603716304036172260,102820975078,284125610047548079492993512,1881880445346907620353327534569,309522645665377284733538795,2466266734841771506305476989421,309522645665335495506235889,2535609513438380695726400180722,37783526084398935413236,24339961177118580650671964993720821,10304078169458791172989369094705654,1822452069906183584195434549751,114094805496,301056916859763688808911353,302266581756288516842918394,3050406367162458202950262493692,309522645611314291016176125,2535609513438362703318928560639]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 49689626697068668019413940078910518586948928680214125758105018106406642208655870929347032471344192303848466949242765239818615266861863235466996722777975609709784320133470715147854983518143524296325766542724060718662196713482706429179149744869208806706026397586121874879022061878580008013356901594688526323170061963975087903971103042798829248524954342241916470864988863221168942712318804382845066622332498700560078995040160280037476067999041433178243683385981231204584620565166778173725566583787691660805072125550604714941191468361728620746623105538372830995409606948436892072482427045383359114063609133964084952613101215523467519862877363894429129237406021142918548772793158787194523253726036064944652864240918167644263633795784631529160755055649733223543750639438446107896990415235740856763123075285219804158477912891483098843584661566172871363431791242040141574631151224632537915369646778187457664710964205760238494289159115692794154429942364801567034160452588707318971696407167827178680121025958120519995353573285444973613142500534091046870343729299109876311694548214499994026004885916819905468917990472832494227178938032867620371381186031032426819566725957339067025494274945311418961682322983162632216982086184490228323027395940725570510266697837554925435270550307856591252256964299038454840254534146958695961100948366612418023169660171433935324633483944690180323388598050549781321894752710432530366626962139766541125657337814728047530147552232981093629546533457869208321821015847881596633878956012356094601451306906993447199803924704475869087396735508971735699845558076689781494619537204921607889417698159406695189768875022478898407407898992445009032083728387971522447826075880543650165373597565274270226749970221359182562122224472461522675420070994845869501918979834207512351698142394621566396235753049299813388536755184206004229610198107217986777711608436307377363926181442403321766331876551393832481226382767329964358492805634686281465713793183906143509614767694306909804969667761944950910510302719702833427540010060475410030357603387294608073846762872041008801393908710602333887365417595886025388299522788982474705014667078566602633437470153749429366407688989736525974003800233649785238388353744874477484809934802853623154134872983895019157962304563147197966063135932461807059025445319477625242507285773913894725705450479585469154618716374380685111510130244044856182713479886511440209192745298116809691586738586309889102768561699194811080805645044077244276577783758605636896310667733682353338709966497590252003040936507612419223660250693661060716352307186042807740553470356708359436634115452877294637908660448134946070058084969842271354865707518942404940515442884918356084024637767158918715439751465632844008859872945819886397961261085289429628834396288359569695706656227671799581374552650340880987921219830031983782806515479305593170866457413114351276469412849176577843591840811275515850783359111971227108715174886577678879839401142164986546849629406639856315026826914461151584568593909791207461603736489985978034474271363146338445529891350347393317567137554747773376530248941063471799899888440490062364923777847629548766474443349564642173506548263843357163468046485314594296954889051178589507269330269186610545919514754520837423334076538913035128820963288638406618563675186020781707577308769898168713612332023199573806988183007955001842139870872496631133774404992787341905904404627976364613030152828566399676993288131020266180453017637199366373193363572735264057369777252188236046194362319409639429809420775323652711955374053980887270543740670841874444023000884217822302249055627923709075247758054736892567490482960129902973147628906595329125765195133285599375701145849068502516969017319335283495396887987094247792501218423098949577118153226500328118577854179396604096011569665501833429667343674432146401788616391333124806384482741884728406301879707230538329390883233168303320186040938966591011183969318382172983954567827562573790052926454528280706132136553848770651805295574929672211561554838503839990663007043320756818184397985647848118397691472614685151857359467202080274219076032701928276709293448893412594744698772243544709596334066089969412705117089346937442203210524900639684110979455370391070338440163218717795619041082211009236406391181164393561905583013747545501763401096450876702652268577894880971249420626917666732059142389762)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309522645593277903078920704,555392668548685884668290331002590109766146,24339961175909654795021939850646021,23203690671332491853376231406244361,25475914766626949163754738743677451,24501695551654658545891650421953037,29856974740725743986936139547644430,3793203039553154298817187156495,696982703330798953933988280747377105998355,2060165574030118826483498029589,309521759789234812412006940,25151356598886822673028006196384285,309521759861312195243840032,309521759915355386745229857,24989077542822864908519858592584226,70456386216624323759461067773664432678,23041728506159402222755218484400679,111946928681,372358007887384040822149675,2535602259293131199580342620716,115170382381,37783526090996810486318,461828554846790351815905840,3050356800613450082208637424178,59818018515166774244110451217749119542,23041411585044945912668983036088887,116242420288,479948568225676996370371138,479958604479581744309408327,70457359891139638563532955323616924234,18287738184345493657373514145228260084519866963,115168023124,3060294170850303987673679401558,3050424501049680358194627777113,696982703006230821012279327862065770959450,24339961175909507221069350174233189,116242682470,3080135061992547499192057729639,309520578873324129060917869,25475914766627096899847914417197678,208709323622784552809043522679245017714,1938453072505124126963317885607733932200563,28558900509164714169720504127623796,3783299521304960605267365433975,2535607095586705494845100036728,114097164921,115168154234,3119720129029576518541408604796,4129908222390964493305439720062,233350430241601706659713663,2773151319101256880726643184258,2535573237251032055952574288515,2535607091896960308367111754372,309522350373275547270025864,116242879113,25475914766626949163759140548285066,29856974740725743914825768682164876,3109858921414614335080339772045,3109858930269051490465220039361,30550618566386754687682,20771653682736427690286361563796216,309522350517419321306485557,309521759627074433057067831,2535602251470738844645879747384,3070244839271966393151471260475,2535534551182082505856134976398,2535602251470738844641315820433,20771653682736427690297390237979547,309522055369566930322854862,22717170333583424735482398665905103,1146472047686256346320537385374043403110410450386981841,421299991166081417485227239939604989181623950349543852220010370009,3080101211478870072072065389530,25232189124438297957444504305406939,30551285371840019305436,6277859079332372790408631149147925245480900972514119422957,677999305837914780165746330725319870006383551133552229708604281855]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3239310728169308632191834779157011661404588024138414207695545487416334100255832889977541259568748125749351254893380353234790581049693745079479461559491837482425364404882882800732368958001151759735736298470187497031768717220216209121159965429538075315261162656100522941177143569973375267974215729652148012694488972559550474431727091499171070380753801906811115926367835198294257574699703208373252016758363733970594156154261003549584495503271144374558258956345248801159262500490300710675904158442401350425682944893241761901111925258049469222774452988886317434424969476685976449766946142518792257800199743660734007555165776380173879267730122446570892740688495345566789646436777388197386695501645732940466214871012802434949633095640844269483415549443665861184765522007766412522855300566428552614315839936875872549308883975752645500209970471401570247434737176857058452464165788428786701495065690935928335907899336972040674969922886569966142851902065681799276842430781709679928458755825698143923989201777921538048052664453617865269569794556641525763002076981586456327419144916463210789038472201879305440372040979794466182552485375026422267271663496156325215137808445498892323916760764089064525204935097439936897727886590985875915657532533180500253809632918571132840941600891556231203470728494553749285863463003560819717624155132656588331746902716811693132317607224283721180034048803511187316540384520518133220424893990710166130616701280706936977285416423363778631086643083811611489331490801271454747641321263119573613832846630092875321117908159407581294518917114167893569061546732392313755927040831701362798507589378278306543286780385875640061393545330909497063428433544350028539995397923172986981347346845060913433048932941415087937224788491451156800404223132463282593873666287587295430310257955646037869028396815130101092608896394595807674899602961002477463202356661906577607484158171417806556176875199209984378404091687554817982569759709688056248708298857184821376512769087084477339981529934612494042438023891517070718591847972286382522489509898776480767402335900353421809951783932750651732949433668247632836474358958291007004296018890294970806390415594515498774443345207047255028049113499310781393753169303093393306228808340985238266134282595456452008023158850838271342178388134186487812130170705754082013602208024682559564930371571691747434798191803406611293956431633639033561032536651970739464994263728880715592578147409917539393847954901239363794657916500491858330720935497876572689356549101716710793200217909709016910250736287827274191365972650304526515811611448061012821234939230354130344043858120563947532319291182036839129607024574411143394470288152903036674054840410930600615204297609451097991112764752563557655372036090868891718692653916407848625991043766641866162802149162353152035453197207307834605414253982163438803350888542727657640225092353270337674007556391711753509075681353655935941160159119602130767042793366878653915445450628737374570597244934879397878230760677257334473893399176822308682154077046836453180521451451674683202318544134757036293947867046774013371954090040163128418536538768)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3060299007143878265344639767553,84566512797,22068380834827200363113491885987103,3783299521305122734856098256167,28558900509164714133691705498047785,3783299521305122776637540635948,3783299521305122741453168022829,115169989934,3080135061402197639036995769647,84567299376,3119749143249625618192473396529,379621450313938518376617290,25475914764209097614608468057953772,23041728506161468258095874416711149,77103986340849304360926141043612718576,1393964739045377496753060053504450266568179,3367345621852282965716307154420,20771653708129330714985940565136885,285334240503053957113157110,3783299521305122770042350048759,2466271570988042082564615312888,3109780340941191465814249510393,22717170333585490824875045145941498,111947453947,113021064700,374776154674522877107836414,3109852885197285618142229108223]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 12067636802997555209643155658854313798122929680040444248274030514108283063027209571525309554523481522622211502298551708885082810712126113861969394666321421957620915639524682842072763731374758127964747890785054294917307496856946407986907975149889142512526494423112512969396899041225272049014562863433768346326734916985893222582117114307781612457948971690525340538047207907775565602419109512076511991026776221937749666643344135273764067390478891355457750996695501898755552938320644956485571642652409636566066096750054018825682733498555666043217503810752397195865058200240074594216725345500693306717940333382711648422705871671635801608367779142592159570365320476690885406929121764286321712559737990973777521752745575657618916860431571154501343493887318091273399909282801493762155410984273471869103050711853696514753476794069834637304787913073425133529212709618899453421161937081754012689887827261145230269557069237580256822911710904784579229136071437310712262901981779314502296105197130673286260637325335551934383259417328453669399808445908909735998271561213131517165403910828553559758546504658367481679633858033672457830430234664558971834350489044400103174604400991058369326955797134672708936661757840160939925815784914225674346922845143175452742072207998465336443112227540281287584188405418970615756366205533080113262581796707495710857835225931627561715377126895981111701575896098239995138910649631069388485481370725293457391121604868349728485290697737901676235297128926070652533086058051403061755652473046157745956105087842521070477443378777127202259875075544881518846752836066787558477907631575565308215068108615198021021085604130127852492642699607084635583877169268527904924517469955862975402030133972845530705499610986946595415131818629049396501295604885632394418697797462211961663082039745846021166611940204090136460142044262848958830110780109569448155798527463519817714134658673192144573259946603897403713918542082305308858488292157981403305856714731949706725160656372472914198330002088351524098194752931724537031784904670934119187638968838552304758030396141146506795399913236687156770225774992770371191309656831233268279400037439180201439839055503416047854796145659244860631167854306443097151189037404452678649024508150896978102104045307455152425654959620633108982376867264534777800970605996045796742996099580058387942126682602376963529160436494489723149046342541570890084458169988349595414655496703679987538087841000793841165478576008009592535853458700715765060624657990785449803429179459639501744849432797882931382212528675736266925018477677064542507753712274885567924652333738172774040478407441097197716577420307388656860587239192772929771879949278630741627473888961916273509244263665340089099314446767304426681038869320749793738622387587487220605000352085878893292982965856799975366087777619691744278422254493452019862890173575953620999259561618)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2476177510334501825987165656579,114094020100,113020540421,109799773702,4549820300882864046527025410208304708802713095,461828554846790343225611784,29856974723799011120428926998320650,309522350535497504375313931,24015403004543193405155310282774028,29856974723800044570495402229896717,309522645737434884140307982,2535607095586795566837647447568,3070273863969513885511768938001,309522350535497500080346642,34831632655246777521686,3050424501049698372594478257688,2535573237251068064956504905241,111949288986,3624823851101936661010415195675,374784271350003903954097693,189424401348636873194902144500269454883,84413117695186279659306161701256828452,301057360662648111433389605,463037331795290337393284651,10385851611652834860714722671236652,489630011036498777707058734,3783299521305122770042350179892,32470161148251430590006,29856974723800339718409370964760121,379620269776376397172643386,3783299521304906568672933287483,116241962556,114096772669,23909826915584906827327,302267467254038449236809281,127895220419994674564521869248765150071068923041346,33649779844097590302276,35420667275173707650630,36601258895891119216200,26861378024972473800266,23909718829193849738828,166172485690399667443894345174160053839,34684040540910610683473,421300193161394363776151493926473549494740672265338353832081135188,33059484033738884519510,2476113429001218344082526770775,32321614270791040505437,307094610216265481500694112,224887063195659512342091361,3109852876342722328979213031011,34240472037204135482981,102822352487,3793203037191682791817545258600,37486702611429177890410,470287197922664710911759980,10385851581424081578169382155884145,1911606726310358863196350617203,374785156793719442012575349,6277859094679790395426133603372373130160663114845836187254,468280382616925646485327670351186534471288,6277862089296377710184895159318359959228064123452544161403,6277862089297091421156829352823131105057941629169802319484,6277859091390475009359184135379813474428097239510939244157,6277862089297046792441181480064054928051472860103157913214,6277859091391813217426570514755541818775928790871529133695,766340221518621646509531230720693760076134965004899968,766340952447846273549235317695395864398831685019014785,766340220671013659875633295833627803922773254161995394,6277859091391144058940388431697700214083853265546881177219,6277859085545092957133686106273747370580874084332716332676,6277859094679924265245496535594777858976990755228088964741,6277862089296377710187555319081861354759179789962623751814,51428221703621958844209132482246382110193044451238811935610503,6277859085544468460035572462565074143562965160887209072264,6277859091391144058940387863740706454792052899018136262281,51428221703616477410117082562075578950163441292264498792142474,421299992196062108847113930133284680398339688856412792444707051147,6277859090294750134876907659269497546802846676343373698704,51428221703620497387162398287944261801482507691080635981141649,51428221703621958844258128490379324195571924690736533779158674,6277859094679790395439426289037851201762978334629416310423,188758245818256041771140290495912908441,32174472690159777060506,32174472690159508330139,30108185147923100735132,32173968282603196323485,32174472685761461819038,34535655966782998517407,33945288098829181195936,34535439789602838222497,27451890065298370401954,34535655962384952006307,31584104822205959607972,31584104809011551475365,29517529023204852635302,30107896891158669956775,30108185147923906336424,31584104822205691008681,309522645737445879256585898,36750112020318482077355,360275537912893099765470892,340930363831959589640279725,340930363327552033328273070,360275538129070279925765807,442483380261475680100226736,336094069753274360757032625,319167042423477278177629874,319167042423459685991585459,324003335781555780356019892,355439244338615427194230453,423142632894712303955416758,233350725623694065024931511,309522350535479910311270072,406213243949297436000261817,372364058473490014717515450,379621450313938522672109243,374785746963422407639733948,2971186666981249111185874327229,1257819624170995367112986007230,67796956609947007405797159546214553279,493256788495342665231177408,493257378863210619048629953,4120007117861997082942353643202,4278463445251997265129083442883,4159626037183951283645597423300,4278468280955347790035913348805,4090253029095270880087980480199,4090272371908672979719595071177,4209078345839049337029869606603,4209121874843481996410426234573,115167762126,115168220879,4248692427096181505826641581777,4248709354123799555275068380883,4248735956100614165207198209749,4248757717651027156438692468439,4129867110352403048884752455385,113023031002,4169507793586349827613654259420,116242487005,105503954654,105504937695,475112864947218479671547617,475123491568991181428037347,106578548452,106579531493,107652290278,107654649575,484794898125908214825686761,108727867114,489619974782594029768021740,109799249646,109798790895,109798921968,766340220849441402193817212597406951886496079424427761,766340220849441402193817212597406951886478487238383346,766340220849441402193817212597406951886447700912805619,766340220849441402193817212597406952012599068014057204,766340220849441402193817212597406951886419095623931637,766340220849441402193817212597406951886465293098850038,766340220849441402193817212597406951886469691145361143,766340220849441402193817212597407247268590638423774968,766340220849441402193817212597406951886419095623800569,766340220849441402193817212597406951886452098959316730,766340220849441402193817212597406951886419102604629755,766340220849441402193817212597406951886419095893743356,6277859089198623966771750605597963796401753353855042000637,6277859089199070057906282568035450230189752973818980898558,6277859089198624010335204731162527023340337693134818023167,6277862089296823697859630278127189017158993366072088499968,6277859089198623966771750605597957749853977724261260334849,6277859089198623966771750605637587549065442439686554031874,6277859089198891651944694323050317944443571786925859313411,6277859091391590122845019312818675907883449283644172703492,766340221473949389344094866848882516273927651726104325,6277859089198623966771750605597957749854121839449336452870,766340220849441402193817212597406951886419095624488711,30255578934535570724616,34682797512225863112457,4863988760683452172,4863953572553266959,93547390017165154511124811959126146860286232663826,93547390017165154511075281059075351810407879317269,93547390017165154511124811958830782782324766054168,423138205676125801732085529,1267804147680352996499180033819,2505892906980683546669371758364,295012731564541987458783005,499313224086035353103996702,494465713594297782285440799,6277859074216894019626061492830184230191046135209413515043,305893801810869576514279204,766340220671013659875633295833627804120980016277919528,6277859081159249837072259796922334698751694503889344304938,2416735833167861145145346496299,2416739461273719756116578146092,6277859089197999486013172018945724476342409556243125016365,34240327906621554661167,3451289533056224596614576832485819545022164140257268861027793691481904,3070293205454462146271476520753,421299991828206302510385319470132604699725298366217717439652337459,302267467019820483630143285,99064256310,696973397598874853089400212283006481110840,664272391165903886098524722651838063974202,27156778182317086840636,63810651965122397204138449283530168130,1049896470536797712518548264774,2476164203885642158507327035207,2476109802223759500195002423112,264782796933714012697237323,308303831273901288814614348,34978161647371867461453,3109912123005168592740819736399,268409573888093128766494544,6277859094679790438998227710909544356820735700016308066130,411048357058066173695498068,166173297343346817027320409715485775701,2535592580064181918812093323094,309522645611320888891643736,277153449070441320806481346283101099867,2535573237251068093545686013788,3367337156862788462685952022365,77103986340849304360926145442464536414,1257869190129599562512445380448,84415389364680805606876328701983332194,443691420259010822885676899,25232525848965277569521101042521956,277153449228916991009379161167478527846,291384330143556117121472361,2337514919485679563320578938730,29856974723800044570495395517994859,24989077562165678022353925388539756,6277859085545092973467239718478793616822855241057590482797,36601709328421623699311,23041728506159402222755218484008816,5174273840196140618334971227265175119138002801,82955900786,3060299007143878265346250643315,61149356139072222536005628373580257140,82955769717,766340220983332996969370675865052805104248793505372024,27585225980556892053241344731944825,37783490024808610928507,4209129124560900398920000542588,32616654085183168976765,309522350535433726526887806,305890702469599640033040255,9898816217095866442381053704083330,3060328028448395935792596391812,51428221664707285185634631087917226136169142277462657303484295,2228553227175809090344280790920,256317659288577711189694346,270822406859797336212019083,3109858921414632362678089488268,51428221664702534992950423050066923129911644385454503197579154,3050424501049698372588841572244,22717170333585195676965467746670485,309522645611320897482626967,287759176754973586400647064,766340220804899808139474030408484433791096469531039642,4107742508908418971,37045314008291889780638,696982703006230876627884922818824138954655,696982703006230876628327896878172300941216,295012731672674566862411681,1393961417435988952411282937866738337585058,295010370201160965587343267,309522645467177112707241892,276876482852898336196401061,51428221610815506784818087315274645076591862485550733890295719,421299991435833558117260288257067304728995125648625861825104877480,51428221535984796031827703877537010475059140114428170577024939,36455018197933184128941,297428959638095568348846003,309522645611320887280113588,24989077512599129068293971209983925,295010370201167567220512694,309522645467170511610943415,309522645683378491520423864,28042438110221288937402,3549179592655148988,3451292827882871594763606913625780411354080194527251133654648722233280,227305653569584767202826178,14929656121781454110424799922886597,2337464144601255746696218023879,3451289536270591173509795316988491089594362517850125774033752803678152,2535573237251032055952574289870,6277865082452355390170191069034038567688134756555688679375,58490900147502390790198005455315539922,421300193161385379195951132024826115915079465818444225291749070805,251482546378121308857997270,362693684952231313743910872,421300193161349458043155014132142143418253717331116336700550977499,29856974740725743986936139279144924,421299991926199205389332704357273224951724666928547761043663394781,3783299521304960611864435202014,123626479682905264308842688850356738016,3050424501049752422387882268641,31288488311733822855139,6277859091757143916363920260406237571898533994726071900133,2693894148418124077380078540776,2287990063768852693607158781930,2278043023158189261682402891755,309522350427382521721100268,34536448719079704205293,36602375944750834128882,34093618750726335109108,84415389364675969903850071763343513590,2535602259293131190786664994808,2535573237251068093545686472697,2535573237251032038360120006650,51428221703621959245497314168672492411214914076599729862121469,3793161928547610526922280998911]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 48615793015014179223865447349358376797303369270298274928370445531711986767065850377516106472794634766399513323039332131280232364663057597908842227655012220529414233691275692932208063627463827048730277880841713461565107100547956530205803787456183499916430908068318093489722799564164776386264603510991101960816431477953491862289271838710186871144423433152188245891615511466399716513791484653530782958350291369295011840568559029770317090484634391608590422560554647728646850849519828852514090800600854755301078796733307600435250607551051745373573041117152944970147701971575779631463952084678871875262045509526730884441587037471361199183698400981946559285681532117870848240632006804456829688417076023505131858789734087837790544570988118201691582161320871895774735741272688538602767259793364829347148425133695763247719301904028887502259054315612484156438614320400111617505891652248320992632641873938825560431653265045824668223057327127673376413704993784260135146600678178174326101291377683814040722865819773320748694678494771029814003331798375752589480239702184359744382230796980119523802202777603378975904258385630985530061206502693000905582651385724728558273629726081014451520851048128775632044091366234730703548898791320305871187959380515676213171846575761684624522289369948241579575397142884251393250297784080681873625596436774125158876951194394319378404646350001766043063423788878722948413917122547042111573620578713329398794729237662736486235990534577293420937614563710623416483798483833458337117629189604453702811092137560411303441988031061732955785588255712100241603274868715724553502039837758366183674956750301453963960973270051533230215660379791178619961824742310745239909525403383762240301028844912669685152094792493884810639131843601382428537265984128427795261790523961778983964114616095423768358996893830590600129418717678358814326370923411212541472719064073734579418952975614381459634532292468021144152884897355765081866002936336759711349998601653259151269600582040264748983014542595495170578467478698649719696016944544786691952696967164167994098943647780707655848272568090135105286474741188862920574391107483508823632211192994273157112222694204241069069170035625526617658855247933645794428762479101945294563970524871716119349118059212126397988896348611616007196399915590440243716009001283166370687702699237612400044512716411048000463274371282223143796268265527607342162926112312013952304964921763197293546239652963956005561605989731684781242357544972027074284360245078953154408675467228578457164371255812713286119906230267857023512293173365744418353533219236298605189062242268442852165897117231559004294643822263848178673040247971070450418425636636413719964595634778331858587025125964753478476561239388454652884754099113542715069838064254333803039286758285307135707208133957640193531298104526746327455387801642974653277768547204722093498820171997728566912281252704010602962827250914460335219304539243676933905097771652042498181247921199820305635770795308957749525191927989847048513442702719417576497684194132736117718035395240784554614217162813019391637043042606748443382379939160598721238521828489859709255768805764033397299177352350218248930532166128181716729540201278277271101000647550287804800731118389847731470776479202151379686584596085074777378886836242415051746710800040461834557534370292171469001208751467236125317212786760590766828237453097276682429470530780902398422391531348634259775891596823201974910599392361352717974151988649948507218990048278884655834609331289882684426949144681879675106357263046798943697345130330562803846442478813656204801309587531190983982788124501744480044952276020041430384513043900783387010115590156583821983431722327543871815038301300602358391560712341324091201289892689283918037235291291257969021623283873076185179930579158440508117747461587317177596813367476018382611778774237066310260875269476357963252824796072213178697907010875631227044351750945503432461217818805172214468342903295084412783322305099762564494270520429257122532009464576302550569656228577147849417003236959408415456425627163565890188594060269492993499822220893389165098109092495608096228358)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [85080896125315515197526168269056841731,461828407020607583086942214,3050424501049698372593137063944,309522645611314290210871305,6277859094680414859847835426720282212166983521673313687566,2535607095439077382511394199567,3050424501049698372587767830546,18243686561005654557808087485114705637470836759,24989077562165678022353925388408863,309521760167550372834744354,23041728536384761700718761183352867,30992779768966032109407788947413031,85080571794990405781694210867874371628,2535592580064145890017490769965,421299991975358801700827257835607290106642083859951283327018375217,6277859094680281098946744508505104092125328004645350185011,222466703393909317098969141,31288920883831541241912,23204334450932379557535878146889790,24340010752750362402902629859858496,6277859094680414946960121358460706100208146522766996838466,3783414369257986177419018442825,3783433726238289540885537298506,2535609513438380730910772795467,421300394028679827339475873775931246978979223204925915976045336653,696982703330798934589699265315005591984206,374785156793719442013100112,6277859094680504084606701032133087258113312489313524160597,67798741600669224645452894423341996119,27599554059083795339353,6277859089930088523618430330075657870512812288067042449498,24339485792427016597706669793253468,308304569161698432016259166,766340221518616210631642468307231519957161948535756899,231612120114247312496990615506911392896845989887850205910024795493606641801319,2822633862414487352197232597097,421299992196077077547597189644129704994001868233201849688391325802,20284568800803837126079475362961517,309521760167585557207357550,6277859094680548664319026610459131426476619411842349570161,6277859091391813217428564356749219192585284501461949651058,224883226723241147033622644,309513494747086293048268917,3451289536070214340501223456915909822098765612995554212874248536103032,1393961417436008766705761641601685162563707,309522645683402684265076860,631635859755516942799583184777927449516159,2466267936535782815547783387264,3119763660248158914107237439617,32617194543530491058315,309522350535497504375314583,6277862089296377710184895159318359959228028092456501942445,766340221563206798700276579083820296354503370544421040,93547390017165154511095101397888131796518605330612,3070233959825051595825124317365,305895129976429699126925494,3060335274918953139165031372983,6277859074216894019622737854873830707450532934414627412153,766340219020616945754728742050026834112776939840084154,2535609513438380704522493204667,309522645521213711166445759,305895130138592277502957760,766340220849457728436269733197703019024959880809027777,3050406367162404153156858976451,671437375683057604647930438034640251926948766224063353494144981193,3050387024349290319090063022282,411063852395152285389953228,3050387024349290319090063153358,2535602259293131225964594632911,301058097577522590191425744,23041778062448813709110373809428689,23041728506159402168703226862934227,34075706028719610166211281448933588,7601558050696443016214319091137970288889610540590601214170,10304612959555172107361790160672989,544511608499847795289598624654777477372130,2535592584787124941598610725092,2535592584787088910602568505573,421299991828194326235218211384839669771327079386266844526175492327,6277859094680504166274469093158318489323218272937894910188,6277859094680414685619940168671950212227461714362289002737,766340221518605308303215332798329089654504348372867314,302264220284781517201021171,238184952586128548187150595,6277865082452846115454916157393927342244385693462559365380,6277862089296957562229822635921702212132886813654292011272,6277859094680414859847835426700459453584247020234334705930,1176156773175952821371160203562854415210763,51428221703621958531976916978631025204213006750041789613906194,6277859094680414859847835426700459453584246989442640419095,2535573241236087292592080787736,51428221703622690130294678706573381434845521375807037888960795,31288416254140858669341,29856974740725743968868964479965471,766340221518545432563936910999289074490719670887946529,766340221518621668441793161171805662988951459630586146,6277859094680548615318365773843992687750675941667727120675,2248773312146818621128288048869790425094445,309522350373304133230172462,302267762492004611255802159,30992779768966032055331598674663730,6277862089297046792443175322057732301860828570693578430771,281713809660911340265543988,4558181615811565878,17363565088512509717354553282828600,3351078359224916282,170161387176995477069626962895728023870,295010370201167567222085951,299840464462251827968776513,166172485720110228386743467371007908164,309521760131528181208062282,284125314881608709078587723,309522350427347328759077196,34805427028982903952681496392341837,37783490022612004641104,67797524626382444011397843746247809362,3367337155682124784364033808724,766340221161755290117385872366210983910864227820804438,3070196483124643542324197759320,24015373314535170207209913720805722,421299992073447497243983938243520612703966654181183106154441120093,34978125583382422362462,309522350535486509255924063,27585225986602111447124855753578849,307094018911426702230722914,307088411101201899805120868,4549842084271745955562990895324377148685490533,33507511276721658901699567054592359,33832128924828120125821589575047528,51428270755450791482502203414715496717380915405243184892778859,10304058361208794047365393947498863,2060175245436675758910058469744,2268149173217337386396398393713,3208861485036234814373688154483,233348511491954676949621109,1911609144309572031850236909942,12489468219446551586240681779738439122672032125,24339961177119318538453712347699583,22717170333585490806856248589949312,2535534551182010439466004027778,251485055405562098671294853,421299991533880346927665156616206671128582819417726098936910485895,5709682301696517132684382637595283649372756365,35422018535405181606287,30698553024673011177873,3050406367162404153155515980178,64475022316581490175499675575278934420,3060260317385525874907511396757,39881383658228796870685496806610442646,309522350157142350796528023,3060255481682175350000681490840,6277859088833783846116479230221004328834298159535826311577,766340220804905254651186759101273657140563351638284699,51652612997558112590236,6277859084448342210254671087279372739679261352764246759838,309522645467177113512548767,36750039923142027221411,6277859074216894019622737854873819826380286639803672992164,442483380261466868974721445,276876482798848542256011686,372357417537512892522469799,2535609513289851920638067120552,272040041236183747312163241,309522645521233511772428714,2535573237251032031761439431084,6277859094679879576628856242944700369960515334097673558445,233347625940143951204358574,6277859094680280990042429794161248012889423004604781205939,2971186666095715317053902723508,3109852876490368361153159928245,51428246235520676171309966712906044189107071550273554101213622,6277865082452444544150324354861938698857327766196237015479,1109328479248702872074074790328,3050424504739029172934121658809,3050387024349236258299932613050,4090256657200985369275139725756,10304335654941447557899518831368637,23122858178429835316226752189700542,10304612958345950833597208045689279,23041778053986333224013949181925824,7789386226204146541703005213366721,33831970449157917228006705197619650,23041778062452503310179474363816387,15091123008167146522075523541244356,85080896363065285472934564519535352261,166173297363152648434486575964558793159,57163132643667681455728475384666266056,236630168396478300087043061359214991817,70456386216586847059251190246918003146,59819560017913150879960194246011722189,500954137036049498684588010755249750546894,555392668548685893131951695983097139042767,15612209523925131172426983630989572082039036368,128617809089700860333219428829049656055407378110933,1248182324174529051580930222212465619796093981994129878,299849172784728667197675991,51428221535984796031827706536560968938541943803269253277850073,766340220983305772386175007110601925779943661627939291,29856974723800044516414816594991581,1677073689150733352929312835355768517171679,1677068371670753600593998911891938563758564,2139417916241367092773257386470,421299992196071086851761213294562362266524178727627153191445633511,3451291182378142613088456361212878653882104930076450900778240540580329,6277859095045790094953995450786743315560148496395353627115,766340221518327635897965902868090020604566337872370157,2535607095586705494857716996590,766340220983262199627453472051754951049340339036527087,2505820363166608626792581732848,2535609513881102575485661977073,9391710422839058697795013253777547410005151217810722855419,153831522565149952297070764214044320807949333010943]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 11773046989736648902456423769877578198977671498764180342737836914084783720228615607429225296551089527186341012459677618747067295449356602561314024178355104882048334930715596998937076782570304466102827988486407463235854719506546860513150320458069557658231939999824267123460779136777368778731619732572469562899995120477308938065965877829571805923280116651790208131409194650679545099232969418793043751829267980823064793319620208590925604666292331877488325555090045177487618777895282381387314739778026131363879822762383242852651383248899000170012526100255941564043080599437281779894237743989811030266714583926061898540941728752508580800070612817205632901454034224192346279483383575519277961827108253480439969413441841126004907433585307037452512123491843272655695696937503623121018575665325590882929644923803656652383358734046281581697861264026578306215724935906985309147714308517585283683832139133520377417948126147222610900941148649515694145011041483752471117455272981015785365969458137149085707607410167835317453568035846555537750834094348706982248475391114025801706077117658750283984508217459428810169573180607933269061172702875319919930251636137922647435404804710829645532845899777783686719708579620452775891463548089188496223013103634701747389362311821407827566638870958049350993825302249148289977823986062028647617759227690917899062900718750491391251306766414757199589409004764669110453859545434585679660718643047930363821301904775410198417335439868004816201257617473064595107775306768239359649248127076465545238550448382438650020192182194488427479346679525713275640730339031361599626881038115945874105400151104072380498896405714649193159901063081645244825074897036929571690395092291124396647830253571767278518965683524040220961262949080476643162133567827663224019193031540234851648141750927063913863426783043634723654605281161564927134208965775477205594772410840858129994513008479883429568333776413441657544053371071303474020682362940317551694095571622633657558627841225965257846503884854332818513444016255777232329616983280558226043563598092358933314929011430502310557515625887996472804713887068946060620915902128622006408527353317580267124998990461887545174984659110412966332698169838968176916863489477453565735883708436999694803831373893017565547015907617288246214766766861235268824133836054105704442718900371633582992967400574341637133702904825689767679084369153560747851418089490691399540123389989676104867639781210968233913698480349033851679556638580566865264936910657824236761618372442139324414164538037124669265304441100748023182194314154286183509878789676688739720089323745800086657319146681951162834903337208782211325151610603681294605608883827980729636749072454343534834690442853639507267202921651916433581512130560227890501869296280247613247661060185947908303874909785849581502938933210886057845871510784042817241537698567818904099421597205847466473826388095109093371806445324697053336354792440375682373779373208437592577965299640969577588171406262004050678965174275914168675522399410076778929161072644772043721961342124539656651963326434664798046083017317557277681690148347161598719448717182823859942744585952280717650360524760803452317400808862173803524847091682335984332044291353786122597778928967732895876953722584569676972170873201813807033530223116472984239485691270661290786029663363766516260885034625876489793005218392947676283536120020728454168672481445422778463722170391603279159653858071266897259407081131204223202714082156905067271403055764946790915481177272783843458430810696198064161716878572057572756107386896769892361274501319217160299606694495522616325558307631855191746644038791478507395864255212763130582508058816765119726379092162236631421509494609466955189917414791113663727322320098461)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [32174472685761461983772,3109858921414614328486222699037,10304078168249422613473980783991328,461847149182795861154798115,4732914998409410765313405491940431907309776381919142156846,631639182581701491216328069953291956656687,3109912123743038353487761840688,421299992195981277940273709792249101047252162440639813283389020721,3070244840157428127491186432576,150907894869622587603185731867889738111368883313219,2228535090779487476296339364420,37340497948865331534406,6277862089297091421158823194816808478867297339760222837319,6277859094680280881148748984933100997917825824193253120584,309521759915322405422930505,430393531643407235837729355,305894244640800547561445965,19797890041790804217986280237177424,34536502762275232356945,299849024147871589878766164,51428221664707284873331641504686006896234416411890394043423318,2337464144601003531920529037912,309522350085058363916130906,374785747035486605189782108,461828554846755158048348766,2535607095586795531661597350495,14929656121781454110374215408589409,51428221607822351431575295815652884877305407669097800092260964,3783299521305050719057461844582,37340209683300512242280,2535609505025620470633995999849,2535602251470702789458702375530,37783489987422799665773,3783298310312817347042902776431,6277859074216894019625396878862002334525861163967383771761,93547390322074771514797674233453522400746315356788,308309291618191715114621559,3451289534261918561308432654093940775604918064984129993921038988778106,229721881895328943919569531,23041778062448813961316353404705404,61151628056158386069895997406646704765,170161711735163216163064005906252864127,2535609505025620475032310946433,2535607095586705448671249865346,4169484819863274087598871452291,24988770498633535441563695809600133,309522350535486500937538183,379621450331966117467986568,10304424795087642664599623622662798,24502408684908899866776931010026128,309522645737445878182714002,631635859755516942799583328910709858900627,309522645737434879845341844,20771713137712515982387503269485207,307103760846097398616857241,766340220983245866073841267005508709068183614162377371,20771713137710154799146068446354078,84413848149134100233649647578899946143,32322569069099636365984,204721233600970220444824428248038513315,34481364113432920647118142201961125,5709682301696517132684382194459074923416296103,116070898748993955215153833,2535592580064181927614629780138,309522645665377289028508331,6277859094680504166274469093178141247905954811760269236910,309521760077484977357626031,51428221703613919871454734276091215067849060833530351405669045,309521760077484977357626038,2535609513438380717723344640696,51428221703621958844258143112292965635800817173261938660645562,473913974660849086315436737,28272990846017086828687668622318429781125001233353766243517342456189983435,51428270755453715199569507578747416773129647836693685646039762,85080896155026076140375294866635922132,85080896283817784868445319669868370652,10304335691209517672548142758533890,3793203037191682791815397776219,696982703330798950301011905231397888138082,36541644760454203884309822994275114602099519560591,93547390322084740724766061102500300922906723654567,3050356800613450073411470662569,25151445730569651220407800007072682,309522350085040771729628076,270832296566752751265913773,2535534550886916610472092867503,2505823989944067470680105851824,2535607095586705494845100039089,421300394028679831359497270128914724296820272275879833642081098680,6277859090294750194769927794250726212013146003967815556028,2812672312627556874104831581164,61151384419650298246720488980674386927,296215310965552139463990258,766340221518327634568656727916276308827481159514823667,2535573237251068093545686473716,28272963787327691022071115751760213990960259071366478224969040142383356927]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 149762648069457229457769862343106596175622805453424173564568811869401048073827819387471897732648745313079766981452407164787650410560652730718091646122465986644979802840045156324152114680552531554100944137271195183384956287233217063866284318193635936044803919872862211950373028769631141793033038434672622457805029193546435263353725596025109235021342413872571454274888400171619807255429945320562352120169929816668379113217354989638840622230709588154356456591446939191171793513774275119121085287690722983762746853648755217060005870312881401122414418512413641139758027943308294935871285844543633830607164662777381294419759837991811839629198155269789604647911264084881124323593404750482620421349452647231457203809718041614068699342791853645240730231290121078223295013408193950395872954017950168329940932289365956999397935962294638253963132892617332374683598069207220510610484101140099902277887028034151890581544916876401067036073925600944386401553537731932137130430768302285070456184485466361000136453697935662008675652489931773323387095142458492847278280446249329414073155607135553955327173837328736660020685823614849795927916241029510768786684234415187302366473124048923816841294045141280733952759244618936625145346989339756929002570489339502220262114644710484361572490370169710492073157717686615753238598779170931842519974448108559387569713493363786303781962310514229658935410708976900594159569806518317707288729752126139955151641240323148217915424269875300460501502327993412270086157165635336897934985909672240045771371196048005455887184361396766974603635789301086162011932504262879036746210522555754652608730383974939618745023516456677922099090371088095210614513745281542846282238743275806988764735649233799832932800670951619013130047523357552824099311356792896966099145766627139600239409135500942971402997767580368751940962433976537611692925912879371843215666143749926107485623089140289997656947702392936226218434593997567844105966055740302897288983237549422036425556432519826423762574751165941464919403043473558645321552936457157324676378098172965201000076229166094270300172922057574712357405514611600681170673070578341341415822861791829727937971834423595602484534929587717278590182130446331820116487784449521210803948504508349350848643814023606111078564583621571267695692153336401985344643344560378700736041202359980482767151996970939655906837125684652513845768328000618049598100582914557835090862692433398541995444933761385304893155053315145650451889850087952835524931895145662515140672909649526306220418930254047943562064579694166425873878180342519004211334655866515614389510261249303090495105963135909245548690142957085684272516540250370179891365988507475816796888334298601543765559518614508793069304637775048585646940506554150142013310346045662737165117112788843110881787233024193217446010685250212196748204809623295579020749552557708069503039751001748236479769240263762221282515222287663648268004698021032239318062078283951061121595861721703383025800471537404667483013646811579514211290832661935387050777907565567885384751042459644179006670525608372971017769449650921804992155889858852149819821241027011081825050201711606909613046023895443145703823391581017892845)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51428221535984796031827708530889819686655608449510630558964738,1911609144309427916661892881412,2535534551182082505858819595270,380830377106427428381629578,3451292827882945169516075904392914134636766168376026343444167918263479,309521760077504764539870393,309521760167611957567560956,421300394028676836377133339531484117170998281180420629209026305280,309522645521213707139390721,309522350535468914121022727,1911606726310088612032457252112,309522350535444721643166993,2535592585820268684139981970706,309522350535468915193945363,20771415959560454656406689971477793,3050387024349290323488914840906,51428270755454080619645652287915366585245850444696749017308494,2535534551181866324276317560228,4288357287075164736513544494501,2535602259293131190792571592102,286548479795708716500524455,3451289536069552251533696493378189975767026320835160526666504263605672,2535609505025620501427033480617,309522350283243142510419370,2535592584786602453677386997163,51428270755453715377806674491085974987308667730029433360915884,1393964737909513034091521481214603940961717,7133802972878183862,94767848887,766340221607590508382508464377654614298896497137851833,766340219020627838779614731020448062479013926472949184,3367314186239072009213235207617,253907698650631609837525103239092182466,4090275999424091667344141688260,3070244840157428127488770416069,51428221610819526137360878355505119460359565598115532780510664,3050406367162404153156858846665,285334240503053958723575242,29856974723800339592247008747101644,278652987691169936929410347135479992508839138244348536835483635825842119679445,3050406367162458202950262365655,2535609513881102575481635446233,6277859094314593413849684980043879379846985593667391757786,6277859094680058047924658936730203347081667421633624317406,139579116047406914187329197901857014482057622167009,3109815400085126236027799641571,10304424822893084197823454422932967,3050387024349236269293706845673,4558194811560861163,10304058361208794047365393947598316,45749042318667342388718,6277859091391590139184554451004754275553497572140308405743,2773169452988929417928004312563,309522350517454505678577141,24015403058946036005546125238115831,3525789855851890215112350801402,34683914569881133915643,3783299521305122741461758975485,46407985052677189440109368644058580295515747065342,3119711666549271614484414111231]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2812251504698044206683302873320505021601650909030957025906563685023657839736363257376920125248161214745731311303762499657027058726763940277712951598066972690154547786994531637023547263778707112967625868827824045500499115710469334341380300829113020543062040298292520712683075228508542680094888755504706270333158238675801503614327027652902878427464746304073183721693643840676968872698603251695764122364605357402872952904362705731126019285654521376312804990643787478632122973907367738093489893674996004220682591613402747528348899285535113299941276167525918469037564608112693662763257261395376964671986991016038242025277621674657689012341017757315934309993399151454940227046073509177036942189524790446193619629841896832436779597932203912145359406653512060076302957529328008210269779300721470921640577887459558303183277865570254954595297657432516414454771008010252995689307702498486383512092287428946103445719544986886858058984917226071252672547710629345471408045282580327894830445071030245031217231549060505652453314824896985550321747414800488254838248319878145162928045895783106017915461349697332565740083317528770835510491680315516166021098993443928445001304025473441119593054982960863574410545012956172351604076567468037128626594589589350207605837079188586554855832901401647451974925619532058978001714762464248706947516930136225985590237571849092284312509865350772480343955983102313278502839664814335422922964778914492741202678473380794356854807612424454562490549292143184890461939218644505034086287020237087592931768370141083710574955255226515208588332783560427429818182765521880768344682280788540259358706480184872877393949176689361241152720690808166620649270761379618156144862102349730823269197314576086936406548935132100859914883210065677954987234048151549811464166047371053689391197314977908661739112400676038819772595289825966261363529056365360344722606109509824210588603355882037091034707274552703849534790959631604552289524924258863700906515484821833539026904256502961210341704549192404786973647375511521405001206563770394072262692894269235262628962498806973227635921966881238794023446473680055428842173711693006491263105692969971136990965808167713755050915048905697331075269802145791101315851235797809520886227636362508895553202983256602574349465726672474761722031593896022635200055431626833606442676149798208841757756701184519544472178749449433334462736297416470093744613269896317162088590759490165133438771928775783175696941378331987214761569516083768585884184884325008604199989244781562447733327769096034660298858765554195384259632367667946163566631284454707597133359326317918281173008534068189794725838534244809615886816491565074387648923489057554037159242978764401900846937134834377600834058625571430648027162578653614721128338144046946196676251680801527821706195624142391853439041874058059446012783273697126815827846948122778755500576805581798697988308642086188760477610590397052152048925729284166132316627340348362404402222511085174583895736192422424293877235157562368527310889407269850525397861209241670470810945911732592805922627337)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10304583293725074915864007892966913,10313855496060024175246968757761005057387677263402543744483771024277923634525097732293390212734484,295010370147117773816503831,3451289536070140795681404080426528463537200282657463116059484855377437,3451289534463031078992742497998558247995601935076102230348597756075550,51428221664707285007185113356706360884187451991250737701756448,3451289528636875240719191579691728672938887192926375217712427188756003,766340221473949391338667027271987785764900343192919588,1109328481019049873395005070888,6277859091391590139171261765339276203950587859606213140025,1257864358263297914518566247994,766340221473949393997772055949136385026080775794761276,6277865082452489259975596701543547912725004248774870736445,22717170368644487329777069427564098,84415146411566400552751388912343621191,11419266603400507901240208121864782365237583433,3451289536070018067317107023496246774257194887764396304589258661469784,2822606057120726298712267988569,3783433712218764044851245456986,3451289524820274767997137824312049773002635030644869691747167631449691,3451289524820274767997137824312049772353538481654391606507556328054364,9637098301183729758303040835403729516487396771178058227293,9539018586568312871368106625666109728735797467358307688030,9833257730414563532172909254878969091990595378817559305823,9931337445029980419107843464616588879742194682637309845088,10004897230991543084309044121919803728378322586031691046497,9710658087145292423504241492706944365123524674572439428706,9833257730414563532172909254878969099813023804347127602787,9539018586568312871368106625666109736558225892887875984996,9637098301183729758303040835403729524309825196707626524261,10029417159645397306042777674354208667493793986457060384358,9735178015799146645237975045141349304238996074997808766567,3451289524820274767997137824312052431783145158970745504602960911539816,5513815960264182305455184124553206653235711243112627998201296112000618,3090490889684840411908110599386503897940703929016308607400675035494914355024240235,3451289524820274767997137824312039138529572202327408502169454495538796,2297546662587699105647496494047011663481433428985363052461622935410099048222432878,51428221535984795808749464516521340924068894426060856734490223,2608795798457605038946055301750364759791083056074809209999583202835770059891351152,3451289524820274767997137824312052432756819674282745383143350217154161,28272963787327690899432553056764311735120187241712777073671689158315351667,3451289524820274767997137824312039138529403840062443127732150403898997,56377825827973983313526,421299992245086994896488224970634950575890404518643298565837463159,20122061917828599153269237808111224,183777976978065778931408505,421299991828119490042897319026466731417931778041589198902738296442,24015492194255641885658020816920187,411048357058066157857316477,3367337155829698736953710190207,229719520423821942127828608,231612119345788443848151474641013420205404365965685584140849346363648330833537,28272963787327690899432553056764311740437585982861379433705747081196674691,61151384419650298246720495578549460619,421299991999893700150666388321785947006256957219819532342848560782,9099754955253289049355420028574185377814191761,631625222361400860412625312357990850502353,93547479546848923242181828571111511696936569315074,28272963787327690899432553056764311750407364155867495576665956792095874819,3090490889684840411908110599386503898654355008595062654666831664204308993152327433,461842574390338143584493323,152372072667166681475354252415759170083832819523345,3451289533457689373497989863292579327799378230458209360156967634116373,11419293827322497452717659432482458985823084317,5709682301696517112872505862614483629014392607,2436557382677474330519436304160,51428221679673792702569292598250361133264357774906362645094178,2515719046891646965199987908387,766340221161749842276445147888506478187644999366778663,1911606726310214734813867056936,231612120114225910290750951842344202968632035157281963310125912484066979651375,421299992220438349235583392388653135255548807759733525988066893618,766340220938508259406860526238766075907929740861415220,231612230582615615101655089039507585392779921928134299138331323269430514458431,421299992220567066242634003237566012159183746629465891566450810690,1709784646780773366659653855012436197449539,85080896402660023916952910240332816201,85080896283817785163665322033730821963,421299992196071086850735313673903209114069234229892076893550321485,154209109150353388801793822260113710929,766340221117148338586698236132200470591009734396649440,664292329748109851069134687919590429302759,372361697218184384223158248,642511599809138600658772494793726065516524,46773717399172954964106929887760680449160205869039,5621570180093079924386776836701919040690339184347347942441955997032447]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4285733973615544542655425325177074688521914601997150805869003017364792185564841562876091977777256623997525821918669299210787237326249849264903602595611053299005200794136887219082816353557367182186908026978106432594341066842935515517826428992518722159086884723170638291927510919578098849392642946677606239302889401452009992080832898612546605526730543264691936748011570381674926407949632796905342940993419314194918489463460445786893829672247954367395658002502158118649302585451586837727577702938269615547033854764590648537138065137804127519857029788625587134537641117388888224045016241501447144916939025632782834418208024099189016297949752711030964930428648733718707602330894158066957307679344070320252218444493980541183630750205531450995507363615235976771842550731566898516310695302039618771278204933527797425658897814109875236821548455959561823500028971575946751061482412873138083815533742401083975429324708505731056922829984969722559866869642116934855186095216551550161991338503905283180730341803713985501019514214732732691021329047527238787733330261043660203505992126004690725416760167622183793729944725661948602418827400318664521953962287055632269619982793314503054711388574818780279605958050241847774817431486583796827979808748559669080235853024180270777391274967087185298581662285956262807075452891381306587009726349314490395102017004607752884833622859680456039237572379339259562696614881525566662761852773135044958986883476794151367088731931508445176169552566715648576531279448602017775368520480361896991182686166305150966929612805113202014098494179677868753405441381918026961977525679325605798229961386417859788332418676658071934900463666172714033957554407586331446910273629567926201302210889071282887472038147757304613625847518865112238012913683954980966549041305848249671982814009597721597007702574919393376593276803606220343358099554416291862686255374930891396144257683941686448184869838306358242396732795986408046974831210364213343057768567323698041980526176393098793431625985609655906864340001680023202198194012894262625988851781774783002809558965483791693526931625796039501516106514845424288599032482980548743283906849821326722535649120572827351397447631384619612947953110120905489242757270691203773506886289156485332749125099450935787049100023211636579133371249183165506881030989736075590275800082576435879711053678692149999686879237118065636418436047164076694519994280165758136214501726704728076394380384562190009061598758019524975852646479853548376670620909869804415897611868580397156377221596332692846658371234315746851545322519208322971650624509199215430262735440333960794038664948054519423388010944593262795004826818540174433297542178830097238909500902360037105991996000664406827682108651639002239071941941287452664640020450412643453730787151563718860264392331352101940092379522197524440873492506203256326341928932290031209540681295577820765671178918123959265994062753167182328902622567996736147763018148432190170411120478751084360784661168252547918128370017110487341709669285453963396113634382481472627845225417990997212143259419892449393372430382196753599255193536108734077292199452683034146120110238464427802764760890996682500997015998)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [31732093114755835895834,10304583293724484584011658028687463,3050483738267285536828725960945,411052931922660649335398707,93547390251282746509577009062162350068855031374193,3367314185206000234111855010162,20771693319791555742423152992592243,9735178015799146645237975045141349304238996099191091175797,23041778053986333115929757148324214,64474454409112587928980013229250781561,2535607091896906265157354627451,2085376634133427448864734889298414429512077,3070215825937757376390993781135,761599071410886724960980670417098824988461821232167772432024556102885107299712139369462565942897789837716,29856974723800339790458168908751253,274490611761449387114373338842778411417,766340221518588974749603127760547246926118670485332379,6277859094680414859847835426700459454027022962980334248353,2519867473923346200860752785263689888753440524162785955080384690159228113316422052,51428221703619035528707699690665352849962988231771178638418355,309522350427382523064328629,3451289524820274767997137824312049770325040011625099875431367225516471,274490611761449387114373297056504291770,309522645611279106643567035,631603954388920033909855359428586725712316,28558900509164714169720502517014974,308309291618191681019158976,29856974723800044570495393638949313,231612119345788443848151474641013420270751209216577809142611093842770335572418,28558900509164714133685108428284355,2535609513438434760912161186244,2535602251470738844645074444741,2416744297419774144187285807561,20771653691198022821730477071802832,18821502259918431073464291279233119547240081154226292924568066253536978023163064263124,2248670961509874850176664857702510758207965,85080896402679373814301015759250825697,18421450109367996951436727599666511014476194275,70525840039762178917671576989654463522384851476972,2535573237251068093547833958893,231612119345788443848151474641013241734093275283768770465067226648488102273518,2535602251470702782861632610799,2535573237251032036160559882736,76735950926670308411697885165700934310487121417098577856897521,20771653682734361600893746494284274,75109576449610175839352366977792909811,2307781390870665064049204208116,30992789678531565876379096182628853,270831410996936424983110134,309521760167611957566513655,3451289536070140795679575776104945551405055019286368445117294240768506,209169109764028547329696252,28272963854799404306778250537719551541783343175042861023715614965188174334,1328608593064991703390007661587834612556287]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 42678686576233211837549969953202042212663117305101607088771534786537782056461579945398114632410595389587316144412072858851750921199347509151231941685478005202897896389836104919287470903033783652926728929460279847897067677749058496727121770776707283343326589781286858885287179028559784799771717522127731339487196814483338135461140267212878033186526702852916057429760385297810407542829072186908215799034221575186837404518513161548662794909316257643996757048079194106693199078131249625529192135636652061075274927368138369600320500727530109017518722938642798498087240391911899455315550602095233299922870960838115147532448525552618855652421927907248442718646290578872122274637456014470795735615996267416960535723768308266071424414712461707361118433682715404739940299063404026563309956144503532433860204185199472113312397512639737565473430559381899667923808322642915354760633066047310996170841718451163015193088914188761892169211771640268660039503533204787950339073572404477854763405548237628171813438105856186900981469523837009748774572570150612764089029574847425181047564875294080510499693989948344737972363492179164604560710390751238006358447916305180442265407615976062711284559466484596677750135922732090767790684075915313270326503243055464523306750826165559765731421063265781105394511206098206700936908184228220672842439153240307887963545179331066349743617696605151868693816958771260309648100404128760947204464493502345144353025161495505289570379756642136337196480084218659487363575101721554001813696768302982165698561242044796731793088435044336726226145194006486389350535977437289943528295347638912947167469772197562410484071144471578760708365120426319831874239535989684314380375864400069685540029375946951007787901053876442256307194610162292629403379923163663974527745562664474737939291772025921632253786712780561915564661009498665827225335042353672196777914129395295989474062592522325727093675705335253328959454142497322751806522790183578461829698682629637954143234056157770897025496594753864597284158169159141335058099847784675480920009562710171551317435144836247775251660838685628549414689350824732692814635132292752701011794417538894619013977741309441329683801060772877032869608150423039296588871679337360289893824424903418404672817589222504271566105624449549235486815144225984254186267331817602530492591804987076370285755276642789177812359823788294704066052577172923639705520797817273416873350747622262688972468201769238837229234011014492538675105738343553006587177421791206001539885047605633013225505777802754669119159630373421023928690695471882056027366225498674709571403735113379601740925622665547408568345973085432294391841103959666779089800749296968561646637207399621153007505523103267357194283715233263007643219851767544460318615581579623540519077899187320898163095757023726044338347363608973758325167040981325719604700392369813326610332788706361978015340446642944558120264413082180899719905022865086822687027609163644279660824140736902202417496596397)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [162183666145628870042725544627421127168,28485213949601381163526,373576821215871976015077895,2248733440337309546491374829143192973845003,2248670961509706490331322045985120718823953,309522645521220304209158674,6277859094679879669185660045420139673415672054099648094740,93547390082502692516791531184328544782697998492181,93547390278505335863252086139232318663396488290838,93547390213171121414431901154264394036496991691287,93547390245838228638841993646748356349946739991064,93547390332957825730286672942853442675988667998746,309522350517430324744299035,309521760077484979773547036,309522350517419321306489373,372358007833314454061359646,6277859094680414897980730360387324906713966940091691213343,766340952447813630368114831731389978382996417510285856,2535592584786602458078922711585,309513495017302269079626274,2812717047605735539791866274339,1822467788303400159957789876772,1257864354426267012416873898533,3050387023611366495348329325094,6277865082452845837782510907934286540904086819988257284647,51428221703621958844083900594958887831307279569078618907386408,673073237336936316583884780829248859037544267668623632623703630377,7302192384999163925776390898786858,3451289524820274767997137824312033821130642869911311422329176593670699,33507134947786305012361049418703404,3451289524820274767997137824312049773002635007673508231653533579256365,71786750255154611560057517348058440238,307601010000408471784759861482384019546998804700220610693012963435045416280623,2248712171553710565360928662068665895330352,8609111332312869395384153244458934500662682161,280462239085412488482360411870973103452323416624189824530723130328099472941618,18421373885451976025779508284618478049950409267,377257188682231495594251782151672839114981529850645012497999220399782628631092,2297546662587699105647496494047011663481455219021764273016142414639494459655234101,26861305925578472137271,6277859083351502293071938299080913593405530209548943139385,4090226434055945436083524837947,421299991828194324773225941326015465584146691946072635540753785405,3451289524820274767997137824312049772353370119389426268116641441423935,1110809930898873810537955331693645840949824,421299992196062108847604464856560736255499880283980523081846923847,166173459780906357072363864557716841033,51428221703621959245671542063930540743214853598407040886809165,2268149173217337386396398953040,28272963866321150599114532854310696545932933345218235809184294663605625425,307090182457185464495022675,51428221703616842785526415287805129879836019759912244907516504,31288488529444641350234,29856974740725743986920746115441244,28883300218163141336404689796866656,309522645611318701143827042,29856974723800044444341829394276963,307094019379952797156549220,1911606726310160691618338611814,3451291182378167133031361640567102242479178703217188400545311460336231,6277859091390475009357190293386136100618741528920518730344,28272963787327690899432553056764371643428391573016197145504871138292081257,154865447360554354390292246203767169642,51428221658710011789430794879964619794294411718310958317871724,309522350535431527503635056,309522350427358332196889270,3109852884902137712962876285631,3070293206782573676383035794112,309522645665322302977319618,64474454409112587928980013229250323182,2248670961509864946656350574660313175958257,1682719046561462775773788944126773546207015613958603851133060299742880710446116705568739697638,10304672444757948457363901308773351,766340221518523640535154307567097879748720724002120682,421300193161418310847951090614621028412614421838331900039907681261,766340219020616948414239597203169257498022104048247793,22717259503954093552173531802117107,6277865082452176875318245409348597973662097205896322655226,686258364783762121928405986840573735382650759642908800392134173695]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4763731227525622306295468241564555373105507152019862003497700006755557757741183114673979262021606289623672029500520809004175412865061194490483651608757865677881356474415817416738719765410423841796027935521703509861825956405139890696905318864612189767345174944488441225698326394384497184361376962416126239607652392077373981644453392940856639221799480374128611249841263777798215843986153862723802059191850675781156842874332489386704019765775532036104096042422860524925054812578429726569261156829044123069498958185391235713748561682098141548620813306250588282805348914633707642622948364063778963184400621103404865004164027769000586205043480602780976132191091501652830279111365459840491365049420166060755512976993136904234557424908163479529942262512123252440893717936013912592897824256750318465349031409436607067287188053339070434589512604634552277393928708607510320491025633811294667382186269618848402917224801619284205483597936953880209707134118238201226903779908223863636377183899323749098492392561693881170280293061304143681425430208300324512849575662258020599389542043219416252235330738777914787846998105195407115129845048139758863763404904069609981977728910502799409871055232392114141940502176629909819108596635037011058302531083643986641926357145757282207135043625487277537630697667662810587842522676419075037585514429543899157577284211094195863496774147787209774816304394812745734236224107411745861253721305599724805149424922458718202864455422650112282228412523506251324941938881793115046197476105146152453641598107693652382696667577366923107740464594801518590811907911843408250556897760900754837920236479028544891290594361892080785695176496758215373605500153161889091755134563674104365288729873320694678698592585878201465156203439469426411709159800066173867794191084014388085421586843694027786938622606089798579897416299245787926646290039278986885506164960068426190196075865595537020375118249817023581202669355388374309499674698575812193052259024751548951543229341787088270291669896416394122085849448475655548303113427048560561877926406345126943090947879552593852766715951364865422352871842138632329556295836592510589734854291100941071101545972590328594879709362710126434426888439600692560613838055882083536862934404715609958712721454909860581928079706314756736867571637723379950424846666528502722776039568729310428067332195382367683515363653192912977933507966405592216388259330004941831201544576545461970355907057440885680002707047106681211115087082478856479000671630602275328900860373914919145497884220258024444815669589941500622414208856778970927197446939026520951891489423776363041267397595129309693745603397708716276140108119628690272229754866820088997121299964504379190437945469181800877104081863924736788372253308715586933435635045975559283651321145655582105267947737865284697596196281234122356116705400745408413853351126396233786076893529517673382923749497426309512760165314853076904261988692526560906725155792833743170326546508890126758253093199974616037117784739550222089480567322490730406250785754073381023859621671819362459986026026140747949914283709710095505365994966986446379255555235985861886143581844287293425352145633319545974861707120891659577)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [305891440447455566609851438,93547390017165154511184237918338491122267360764977,25477222246514202538200337923613747,1911609144309572031849968477236,766340220983245873385000951446621556904480807459660853,309522645665344290794284086,3451289524820274773988199303437384089412266645536033689071204618118203,180784176036588914836150370941794526269,147561995675193791893482961208871527488,51428221703623054881108917978187436069518048687493350812197954,154206675261193696308501428277889606723,34978125583383227966532,3525793483662492838916586087494,2971186666981141018193452115017,166173459780896683451999504693614683210,70455412472758985807693058785398694988,309521760131525973862294606,298640689669089370341254223,3367308141019678094922330580050,224887063646008479695152212,51428221703621958844083900595121275863571985168929222754477149,3070244840157410102094338925662,307090182313070274271421535,24340010752750362258767647353644129,421300394028676836374992277430976550504770608447525011274547766370,1633520197175838444958071001301140152165475,3451289535065681897422716555993398689445554726320378763129497774105700,15416473547005324375427447540622439,28272963787327690899432553056764246400906062979695532379973866766628693097,1633514881237727916396617031826245684044908,24340010752750362510993420037792878,188614861694848129923720304,2535592580064181918811824890993,13381753907099467091121092775522914187027948658,6277859094680414859847835426720282212166983521673313690739,766340952447857157932273094850108263945795609843901556,85080896363065285325252525538802050167,25070019022813980751505098938033274,29856974723800339592255804840256640,2535534550886862534286919640197,2535534550886862534286651204742,6277859095045790094952666141611797546477523606741221811335,6277865082452845837781181355400125208464495629297535067370,3783299521305122776650426033388,24339961177118580614634365438305517,2080014525801965701908995551081076813112559,5709682303027043301730011855023843929941484786,309522350157131355680285986,23041778061239888141703923252995390,3109852876342722333381017642310,6277859074216894019622737854873819826822972442369417815367,34805575632566782554999779555321160,2387028896198043255503705384266,204721233600938783650066962570011616588,256314706512429849740223825,93547390017165154511184233081159419015476620731750,61149518437970387446862592061469238631,2535573241531181121590555878762,2535592585820304712929216013675,766340221518588974749603127752082847673347623498720620,77104392404992857814493172601720218989,373638685893565364889146858426612824121254524302137497701759249491756783936880,309522350535479910310225265,2535607093520453959427827049842,4558181610442859892,766340221295554313467628886737720197293458447593547138,93547390322061478829132196161851207180962735236500,93547390017165154511075282268001333504028119049624,25475964284228668315058909844972953,24340010715273661994849125444527529,75109576449606548619117630926098933165,206699983976418677448669186385327203758,309522055369560332448834991,25074467756769996520486311501679986750732862175778960294690318715586132364862436418998,2188929476283169613557740905911,6277859091391144124277925382550353729442237043568333727160,309522350373323932762285498,23041728506160583048569716004267451,3109777922941906226372185761212,766340952447748267574858444075119509711137054614267328,6277859087370631795731921324141042047081554100742258337232,302259497341767516307957201,51428221688650699707190115087253672747642706358516650616726996,19064335871446647207329224017586059410570381911093858591456963914009987279231828239832,104452971080174638774423837468833013870145137543373400665091299186436581438598561917600042838321735133,29856974723799011120373950611498462,280497946928776286155482591,170160981320802880477821166983538058724,379619974628471217819821541,1350402616338675437877422097699664854394345,168167626293144642125332160143993218538,29856974723799454148540266781779436,20284846164661863190820631143327213,85080896313541645766305691673683797487,469073844055673703655155184,28272963787327690899432553056764246400906062920267156939357925796422493681,28558900509164714061609924083754483,96247576869432407137125367534335381748866471530821070140308642682461933100164202906275975963816895992,51428221535984795808809362856164760721124231762033418192233979,14929656108481203861145046913033727]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14755588761302968592849613343634858722469637696976304560243531247087924573536567308628441180278401109826841521908053435379728977278124996904197628947941227287623851243337542709941125204607913227336626794181527678520263136743023989206556692306267241537516213465107142417857841279299289184203597240098422225834754927754782155825161095342918441264974286799581122415973260864823382414724377943952885427940482970993442053280604033073783508332092939694885749249557026826270363308574493391210213465235952850967613161233129085097910546675131735601255120667636508429221342875984285685429312886164908088193142351282283847137972325648423923456344045333081055986313697715656065222044092695839360284072787717585960376674082046334574599114810486017944686298277767635841581674858345176959318939521156282919766652110206199451673470606225836303263652001364131843123652889658680944679388824013712858424307063935418452642964422371032832783353606624509618791591564377226247122087934743558366876492565902216997253296637501564201546941807608994797569256331327297694989214529010261873513354694728628494566676576457977914538261023172134867883935092013718064507816870268731470781794899569012752117716208081038397682803284242357869946086635818934791236380043200094379922911818032794207967765528801263945212712436491037771467840390888408342725877600785103493066684574385621602857900704994386576609332768180173815781511556938679431302898705261797811656352030162159947190302761464886948887524217184713971633092331413895111182577817696740789974055695185536514835484354004819856601032045847554231093586230181580534776461701515403785460669046831124702991670467221608776482406498714554090208258717662009086444810457358259545532190973618754483337117630035816670294125852497921776797980480451545428922934341965188280854419980594365992896153791017218896850212840299735489698310928712130203047363662633161137609930811087379622908392046610035454262648878357560890665199239722789296116913408020865099810340927164556104937574444139042639734207640358298246597126892518325776000291650899405607172674875660455680947032949762485971510202728524273081040147482012132894752982196325130283279234152864478073960628799584407632019262886433245744225949346191487029391079139632494699786307925965954148199639466612513860865373724686928736230832762113006375410780036297079258947750393952508821970590074245801297317634628528707102960881187878336267513444172089449335559037017445573420872989609332435772251906501632210519440385404930935489329463563686125584181691086309138853132509066355988718694987607841620450345079378222482594608084359031343280625491701353197960370301494393277597325154324180202424222039448644091222379765975554026670622436989573498904854957746737909917232177452000485074251236089651357543190967748373783071350756671677735819119693737604448143332176846296854761877093278360779248400995026557346384419965295687149424799275442664068898872569039247417293906550045584062766501654158630704691223591841848145199959770044064478425566783319104409715683947850888399639756965642324960073991538363423843546792119007317447022453223838917832518488369386729531735373179103999889996252281127126650579040414102047019098452210335653237233428237174139627157106699227252561852994319035867327230400129166151166229911044781)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1822467786679834455706182002176,6277859085179628323028137471626827829071894543169733961217,309513494981273472060663300,85080896402675740247755807804422825479,4103816290599479792122311665905450514641462795,2535592580064145857029725791756,766340221563223132254051102847362369206711980822013454,766340952447862632358179442661090239346014926021502480,309518217960358054099691026,766340952447857157932435413563777317177857423605147155,31584104822205691110932,6277859094679745788491218671410897401892860600653511829015,10304335654941447539871924840080920,3783299521305122770040470873625,18824057038719933631408865756587549,421299992220570058302351672546187351722853044767881317493174347294,20771574454571847336582541229401631,20771574454571847300551545187182113,27585225986601521151314490605479464,51428270755453715377806673161533440833231258796052414451066410,500954137036049502311660617508715479311917,51428270755453715377806673161776849563978188144526584075429422,10385851581424081560102206551402033,2535592580064181927608186349120,20284727257128865654763462301918893,6277865082452890716972562798261430101948736230281583437487,2535609505025620501427032958641,2535609505025620501427032958646,22717259503954093588206726867986103,376352562985064962817505133831292777143319934971061473845254066361726583121606,309522645665328900048004809,51428221688650699707190115087253722265244277773727646581696202,2337507670653596796545680418509,3451291182378363322395434117871244933290728148630976312164563000403682,2535592580064181927607917913940,22717259500327316129411219466266459,58490819017866396543912746145714841439,85080896155065975120181635654026569686,9492781785312724356031474748303334,93547390017165154511184236709412617385259834943474,25070019017977687357384608017164276,528176726389724575761953505603520090122230,6277865082452355390170191231303218917215781190332891965436,467379539489390257612572806247144875758577115234290030550687819775]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2324384034278533749475822231631619900789291209432487949414584919643803325124175687398777041610806811211290688022465868935212303460970830700485086493074064742963168128346765391457374552656768676842317137326829699834259699213261203931996738803972098977401309164143540570721276365979428958235657113901109051715853296140768119633183071442927867649193187277095770141167492847826244804863233829969867719804999041417261432974530503377346073781726444765086428040115142912782485446822819820272068561526328232728490107868196100944525586977578717420378067790981076806975532874750600716658891481880764187064812173374344995943264899507780828152431753778066533210607519760112972724472887588069846406536802002330709401295970852684519490880723093617024570097585677956062966423522144243718402614942521515091947995813560472561087714747594022038446173815590419606610888989340365998705904411985680255032046517974448223818593296719063545889281782571323172327751286052647324319048716186420657144968600076990136940637248137983863226355116180404715673033986962457704005808903033559449953453844807054193034340880270486522677167098897178648181398065005881054858274842264739855522342021489185802346744003299458185143285185415069335694840941250907326772434002167342485234719580296867612057212112809665199764972856501206590957328373303831715440093179891883107181257160024389005350826553532935939914006816250506680928669090117715874410152899054772465687010269090804835005592384263807962576571502273514498888746145673308607392626853287265373660385251232599573826565658747378552086021698239473091862026894680118063621319612993393396815554193267642103373969911009554199448589644490322045231057608869615445536997974117339054410181604222688057725397119236878232983546531122156260686963524595284425189570113702766698366259384783693443682729653139487947823083271789228602887625240130042515773000536739895592054973857795892250107103794108934874497895163813515568665215650876836256348173408904305011614784797719338551010454333012902852335940878704225770972286814943572094354152042437919060491905529159131301120535007531451871068288810339121573576082480513652312160696636698841377226026538744412073588131389004053485419639831236559036260855377481360047872319640912579428137681287964895485232497106033329685209586600127324500187246592879806315858415546692693715926214346379147079711416661158899514735781379496230804338400392206861069482380948736304778426473736763800945982643725917640995966221755936484234465507316826999805534553468527723422409675355673424234588126980544375510721959626286141827589522590098215225765710152206772512763187718321897569423100513972255028106924709300461781058950883266614049297594483597706885380649500123554980870304051680632744973742059159359941334859646992685223100081481494163484216028729788232255768692861060967507664538063478044908036950040811887391755131208291625652930175684134849270291706204401537895951388423552162418078083015149629064751643457306002121843281397037931594043375716)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [64472426158248702742460201314458150919,57005344066520614959630067741833998433090504763401,281709381649680333206661130,93547390213171121414431901153673863959774840104971,93547390017165154511184233081159419088061299599373,93547390017165154511184233081159419088061299599375,2535609505025548417440689432592,766340220447891865038781149118610547971911085796501521,93547390017165154511184233081159419088061299599399,93547390017165154511184233081159419015475546695720,11419359132954730775291044077235845763185223778,3050387023758976494331505846372,2535592584786602453675776190565,93547390251282746509577009061571819992132879788139,766340219020616945755621237397225870327660933610645613,1916640452210460521723889052336133914798196,479174069358306724394671279733439860451446,3050406370851734953498916989047,3050406367162404157555710797944,3109852876785516261938224769147,2535534550886916610471824238791,6277859090295463922080729915805161145335887973447204776257,4120001075594442576584351689028,1279411784238097694390653401048855831329912050765091088874939568665390715716992440768809183690,93547390017165154511184233080716048549200222661079,309522350517454505678580184,2535607095439077472671616575961,93547390278505335863252086138641788586681316321755,290177175950145438522714588,30107896884559181425117,51428221535984795808809367509436430428268235086749361753172446,275661653156333624854227423,34535655960183509002720,30107896891158667110881,6277859090293635070390403928269958405898135137961958058466,766340219020616945755621237408112549158797264547097059,766340219020616945755621316641109733485766863450679780,766340219020616945755621316648365207062996687896586725,6277859090293635070390403928210534865570501845149745031654,6277859090293635070390403928210534864242066055865015085543,93547390082502692516791531183738014705975846906344,93547390017165154511184242754041715458405708474857,6277859074216894046853968651043187432793735634824962910698,93547390278505335863252086138641788586674336705003,6277859074216894019630049176758104557002191793724302174700,93547390245838228638841993646157826273224588405229,766340219020616945755621237408111515726797971094120942,3451289524820274768001157533830099525520472913113854803618817414146543,166172485690399667443894345171471870448,81960118116282720946659696758576050802960453153430348332968433,78746242027764740395575772573893725597916047165864762662365682,79750578305426609317789498881606952224492424036979008184429043,78143640261167619042247536789265789621970221043196215349127668,9637098301183729758303041727958541372463878232364506294773,9539018586568312871368107518220921584712278928544755755510,9833257730414563532172910147433780947967076840004007373303,10029417159645397306042778566909020523470275447643508451832,9735178015799146645237975937696161160215477536184256834041,256315296808249004001765882,3451289524820274768001157533830099525845031080854128958381128912349691,673073237336936316583884780836560668056210401811822934212937034236,3090490889684840411908110869144643264336223086978137510000070333939971871090027005,28272963787327690899465482517136175315722494614329217952615475054465427966,3451289524820274768001157533830099525845149937606486380241302299781631]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5303007905842746920335705230123413346964621538617491356822179557109471742881596779844925680191481880257112357653755996700350847414211674326354435784735827076575028124762995324738850838789400702564757171212648388440236430582160141762166695656418514426602692383706433501942000773111321227941731026183195215771905658026251967668021369082996916293873335551533991038410350957012989620025776652910469930837132104808320248577590465124852226011776719495334369199786009931108491446249079555713688851294635274163531464346696507344211389512907080943065299367993254103898459168155868917898690058950632440260700183924788712199776588371294556822999890278194463610512921061941377908234681594465920218959300007962525390317079712867193129469187599673717808408650285480689674523206164955557147210169427437751150286360300771730464649519715759934937954032690104048417250949785397649136885674435732366164703849183381462997993124273960903462225624940762978810333669393603007626047467144556134225661293666945617441055547731692610820250419467110026454892654917881609128603511681862758495081056946994804608583778661386301525664212832938277727337443035212335825558175017070817229374471208007434385573427908570210710761358701667553649117052770368251249220819172254333515346898131984265185646610590356611764699329017296848961962580314455350668679848544855167111770606870164049526875465576562610744532694251894002446170559326466848725532044945177231991059760170047699990175685701597288576903459101386092671537798064853813608340125519543476760667881661100334129738874795497824307740639897844631751664358166502804250679111517550787844967347870696361351815651355338920096408414948475240028952667051956618713409036544766439981037519644258578501348036819338706422507986420885871517801989267304345213056109789174582331954447135531807946373716088032320300862328617635491107586674795914808297271337434275438292877301317288791768819147743608256013565499855902599607900017928152143865194117170051175414940110389792557892012012738369147600942695399719483639555090978847666188150173825475429617072513187351773262524955441697578267972090490550498089338787289086240629472765503475127499284590031934973001523370302984772769098409751559333476606988349688132600302346154767542249211961238889117736868764784061686508285260259977794672414606684889278253412182549387330455429356365796522149043949134584823681371752346362889322233305043303661416108086969324602485265216237228390588426072695813004835749687652996179905955520446887931689896072676565619378622017551551426840483564246661468204950749755254411455508942092832444373143867671750762605956883245150882913694512024717368574437732813193552607150576618698680944569048150056674472845135415627572158362556078911213696745442424926407734269431821390496531950398823326354160387921604191062888835864575827252305109144906154027128996014594329007649388660703115256337778368055467748848982183835854106657880978875135773116211983833565228341995499611177859768017180818643092866526920508353460798171021107560132997155115328208359039000686197733596964228864157989707593868049226663948)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [166172485720110228386743445378624301568,421299990822787447265766300516369570867503708834139238944113076737,35422018535405177448962,766340219020627838779209063014078336541259224539605507,6277859083351502293071938299080913592815000132826791553541,9735178015799146645237975937696161160215477536187210181126,766340221518327634568251059912325615408885992317659655,51428221535984795808809362856732668228716974900060362212387336,766340221518327635897965853348069269150286413024340489,34977837326617988737546,34977837320018503051788,1682719046561462775773789092427877399088405952942529185684306478488891441704666909154180475406,5040567383620451936815618764232063634780596759,51428270755452618939428135224888706799688380890524383572568671,11419359132954730775291044077235845770166053474,299844891104318197011884643,15659694097567212688447393966238313,3109777922941762106782305299050,280497946928776278099339883,421299990822787447265766300516369570986385852765807573061899266668,3451289524820274768001157533830099525845031078432882667842761507613293,3451289524820274768001157533830099525520334236021356742512186434398830,10004897230991543084309045014474615576533258441579241843311,9612578372529875536569308175524136425526861226300239686256,9735178015799146645237975937696161160216360356074927860337,9539018586568312871368107518220921584713161748435426781810,10004897230991543084309045014474615576533330507970446535283,9833257730414563532172910147433780947968031726285883091573,9539018586568312871368107518220921584713233814826631473782,9637098301183729758303041727958541372464833118646382013047,421299990822787447265766300516369571026004770316514010734075718264,3451289524820274768001157533830099524222260021387649961497942762334841,3451289524820274768001157533830099525845031050626408333200552779754106,280462239085412488482360444800433163045574897271324414842449181550633614977659,318456518366406865105719674256408882809929111882500523995262909979678148143741,421299990822787447265766300516369571026019279492979290063928732286,3451289524820274768001157533830099523086276721318191043319593940691583,37548951416065487278413073048320848560859553430089748752367732364086487681,3451289524820274768001157533830099525520472882886134178429445188397698,3451289524820274768001157533830099525520165873756391404121271547767427,3451289524820274768001157533830099525844724041496665558892380212865668,3451289524820274768001157533830099524546818193963037170974802384661125,3451289524820274768001157533830099526413097035098723649329433407040134,3451289524820274768001157533830099524546818186708596809571489277946504,12750606821310380709768534847417956117298332744625917568907646724047784017444493008686570919701130,2327189437432452051675930935967372576079786677179874150431791316732160454233827980,11748971785819385636856125181476317294101347158177332530970315244694063156651079578057612877507214,3451289524820274768001157533830099524222091659122684587060638670695055,309522350283243140362939024,696982702843813119293798148591810379393681,64475022336393367392896024818330774163,3109777922941762106782305397396,4090275999424091673941211458197,127330109177268516052953801731037863700701449706153774424360086989085649468995054005168810,2535607094258431808755455011500,309522350157142350796565165,3451289524820274768001157533830099525520472905857495854744248725351087,79549711049894235533346753620064306899178772390592194417175217,766340221518605329571268972985895929392566493635062450,93547390191405678003159411805581221212621192735413,34805288373654612761776108930771638,3109834742898240070094595467960,664272391165903886098524758687232152709817,2535573237251068093543807232699,3451292827882797984077560400532107704187639546617050824617098586008310,421299992073411573166890955460216118991745007999684558752144861947,766340219020616949078853595098045045535032514186718071,766340219868072489877390615451095637388804820618095499,84410846095022440836413639379034680206,10304048454061554695528710082243474,1154341480712160273555030957971428764265366,6277859081159249837072260689477118741465421425567201930194,6277859094680414810847174590105143473441040051498691242963,1897366487865459034756380683345691945017701863991308948197345921687037127810657257,1043088257780269270888856693535814255330205361854303591307295900524291930736023094305644915711]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 217416537705034906130897989939806158625171716702118015368758479273409243052465480997647265341782629277969209095781556667811139358095934427769072949545570510066968850201931122261622432094773479804569951765222923125959350012205349886717823332875526838875345351760795852921273831671859093549959371882049989028962275848946515257654739653533202046240172632614117118527015079002211674955952138512524615655200695191894146150105889151327876204410069339310442205309109473547404659779850875619081775710399077563051841101700994324756726032409412696031316727066318624070023290153847242577497341029047231801982068325752627560956478070642747256050148776879962328125549383764558521210958911336624651577749529091510582603123331392502832623290362608476486245954426379648801914895450089793372909583340405384571301450986871048522854816728980570628130299713022528809029573539395475803814183220340174981841773079303091544602283747723990749210983079862198394581508040069175457515196804848713524959334656295121051845140416644271007088250455991055651116805266564685918079088267586981248536723070926874339002690675857826114251987450558974681688819290754553297769353569389253345337105871893080167740452766791181765579297441625443107238759560719171229589124964977749294681319937267795204909893233060927528982354743704964309180512667680829965852041708530771911202362297460851555433617791780612788684936413755910452346221645280886898187326654699746177377824535254146617691721987419665670516408190532872063025610826937387542752046518487197120933642229111149399225322778893415660866950907892981916707778377895050515800283722032709320914488083578874741090647484995835582347386676670399892625743575107638033245466301842686521258389387146740501854352996854075637397405385414710218137718456523688845359375156028990301826618150282978980841719918293583449946719854985483499094178994989132639353009362658026746837022909124059514134168206913004678696586290067927823022233395909803816382780966795700095285858543831764963493769363275399178365654597173211992514210530457987025022064697919704763492994905500184075389291085634175813126149423625804967490028976958110280422189285857576318770518542325462879574025393580618152003976900256817730726212796550573453120397868106987199146181361057598350891142944693120517570786393702096556746396852715177536885805751868774989010830899423280727931787286611714616621930328649378013423372449491347266814296056016684875547792586789769351534071719152528070079196783029245680393973912225740096898938657302201891660860397900498864650615835651722973674351633801554159442661154671584389119531233782594470038419998139031645040947752908337246983081333113059534881675200106249695152571842605229004306801677621807029690968699959946336868396763120059909418774915674955840147153645586218805111332800947088787958390443595168153540996373302625990998335879687874787347967250091906360689364939154071264213639416024334171950182036030554929473065123691936670466120793494984642026992353011425715311210096351137748910928827249291957889641692505825842362648450965308745090257768063695129892124981637265451128754590393065563410)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10304583307029900516083011270192144,93547390017165154511184233081159419088061299600465,93547390120614317611936639091635970738342208384082,3451289524820274768001157533830099525520146058253134616873661676792915,855683115325741925605224041489140883310025041049616669617688755336842405441650858069539368004749831515227,290177175950145443086117980,3783433712218764044849366150237,93547390017165154511184233081159419088061299600479,664272391165903889725302217531119676828769,3050356800613450082207563689060,20771693325832642687241608315350123,309522350373323924439936108,504151140505478731842333805,170160981479276131796170146674503888017,295012731564574978445978770,305894982618669680356895892,518642755003768170244353175,309522350427393520863947937,231612119345788443848421232780379548099277083811391082533892886789949099388066,1760192557835185603468021169475568969826106728619626480302624648016473669452495855176147676336,8607261297721852445486232525713533601072085542257125633201,77103905656923706592079835640368344315,766340587072142928882225595965818949824585496975289596,421300193161421285366838907703256156086674426695296608381074844975,93547390017165154511184233081159419088061299600688,2535609513438290645730796743985,37783454024602115386674,766340221518588974749603127759338321106504041310629178,30992789678531565426005931521191227,91354825628437008494630541273189566572489729453372,3060848114840087465879676696982420257657820089816767614097939296336197797370670397,3783299521305050683868794793278,64474454409112588224182001187087494463,506866831876635083306210516108921162891868817259843019880659332417,2608795798457605038946055571508501567978939284541444292569193758499480193171500355,766340220671013659875633295833627803922801841464323396,766340220671013659875633295833627803922771055138745669,766340220671013659875633295833627804048922422239997254,766340220671013659875633295833627803922779851231767879,766340220671013659875633295833627803922793045371301192,766340220671013659875633295833627803922810637557345609,6277859087736943901701187959469078970030902720041581489482,766340221473927608613831416663730687764654741979311435,6277859087736943901701187959469078969735682757268190539084,34683500108955326229837,34683752310534458977614,34093276356190658506063,30256281531265033842000,34093528557769791253841,32322316867520503622994,309522645665344293210205523,309522645737445873887751508,93547390017165154511184233081159419088061299600725,93547390017165154511184233081159419088061299600726,37783489987423336541527,93547390251296039195242473833071604024135558802776,93547479546850252470177619532941679150449810910553,280504588657459513487666522,379611415068972046080716123,461828406966557793710746972,3644649025913052998198540938589,766340221295320182583350496506963755253193068680752478,2971192714266678324347779591519,6277859087370631795731921324141036001124290454289297091936,2812710998254018736017188760929,93547390017165154511184233081159419088061299600738,766340952447829962592499040992719461782441164399095139,2535602256783509215467315277156,9168649468946554613820105131863397,9168649467737186072363105460235622,10385851606819492837555239128575335,20528215268028023045654385540902249,22068380863841420268078161786580330,7139992555891894109362149334494571,10304058361208646437395001294564716,28272963787327690899465484709968663056670789307138784331290821349361757549,373638685893613085123959997815927741005448142913556208510692796576780449918318,253323468170416505179960995191214767092084762975730993913483231648154682797424,3060848114840087465879676697003378191717138858668037073500508985234526993047530865,205410039863459811495823863821762377818408929802554832236853818174912915663554275990187378,1556470559241989832735416851491449721349891138883148911785919344503777762932061166758471413107,3451289524820274768001157533830099525845060805918786991574167532481908,696982702843813119293798148640189428182389,291380788206617160766238070,421299991999872732350445237745357354476119608290574672875224739197,421299990822787449092732610059132309300728267566934914441821203918,51428221649735660985389492485848904104953988904788466666745296,421299991018961844465931080048629911761022254145613427765864476114,421299991607440132158432401665546492100741108070833983113725128168,127330109362559381530376029255376779358210551575574934095240442869001521142502338499358207]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 324378492338150384944538298350551423727810016662989417105213913401628749973424190552894454974392380018765838204311141223255947864604134506938255715740194883461958784065669939232081201386943124053591762173832316577695478897272482055112914075678600279351576291962993643931685564798428282504901300974834609953152245023959777186038480365477345781741010541594057820428440189920933273891410226388070383027684883008398695909510014261786279830390504384068989352267683823688657793399244912052723190737814567542048562822331653660497471970593057510993312503509828576449207584985713225821087207728180255302433980361748199066247697679601284243677105754257973699281174082980587478021857309809367073958470377200154225026578648471983546813125334681548755962551223576447450429636561603077280993104825867358919812330429744219558591859494356108097045787373753605809511041151258539481146754961427402653984419151782285399069832091139306191751902296187584852657249348262610711406737377383387093452703380177054727210253396580870699778775184494479209035531618767048057928240809719018446677611402313808830206296171553189630718120519995739033249801191991453504204551626625243551200836611827217973214161303508972203149763700391399203688522429769582814368575255143297558203929322951227310243184220744512104189889064611390359556686908812501629943981189146086660570489437123143600754934888560093167186260033965585883565829851428858882563788587959062376144277775728698878668728531181062458332475962485501972990462126675146079295560561890423441699084644839613933197620871896080063380970131501120066346943026954740645166971334721336152727390201831931300980437271235255313312458156729697964237125462057486233916165394091362764702534346943465681340801233828717130114704023632882099993447422666921573067790694528133853420768364362312335178109244402459115518437688008352980085482630013724174938874651857277447475957379225454414177019614849346273055980020212676046105793525559681757040805809607798794718887821435424586284592664285182681180185985512673709470189821264959750927486887762270700748370433592209397395066037714173395529484993090988490264341803524706529945367971049789715955025029478531737447338597226429872491733909922379045128616596257578112513334245859845850319531721275680401785599572440766532191809653432859238615694918156614954390654339371025896866581806906946606003268602291426429491191679003964750410052211363396905001124870320243886470908517487657067190129299677967204964610507845683253861668257143814835036246792043681337139878050530028142403788781242332461707800423564601300241881819766162506936586190117334366871535508558374756542091863492836613366078974540765569705240921818680603083079117992689591145971384089327439840546025360835322321833394998268642547762804712015048640996708392319917419405897463716956794885811347828466201557450139437212698721249563551495872284794281311670488998206424076314515332348598351638740022728582318913330842183172800486574902749124107308334200244134002227415587906630176549751811973352050116776661141048123422815100780523901181413141367517224162651743582050608709616816310256569462779168303954550303252757782015478738547065364221)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [29856974740725743986933940524133980,12282968544799613157454880608018705322752194949223179305298594340247264585749922343554279366864483,3070244840157428127490381033061,3783298311641271234289026444904,20771653702077174444496440068648608,2535609513881156653866368151233,2223439725475816740576411063659420931621600878871610369871421907493789286448148165,231612119345788443848421232780379548164617945454934922281847529868356595461832,12283078546237947470164718803688366098042766006766697400338563580491197401711380852411302369373903,2535602251470738802859873709818,2297546662587699105647496494047011663481455219021764134346305833003578402418765679,11419337386787721847617069911067638701655338897,6277859074216894019630049176817542606063208154159940022264,11419359156883430907256619871803344664068403197,309522350373323933029904382,20771693327046291269746035371716607]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 43245904382869256467097769567600835937636308687773764938386500353955691796347482897059959859598429478395521868672004423922285969666828352696847616640854873018221399994003000195976002524918798989522091936589462563545359968022043100563411871843935468596382161099978997372535732000765208250535130688621676504343506572963729470068205068973939622048583335938434277658599308749397441448290923961649952605889890035013588064623530366401900387060571125789151561807108411255030761778042256473979596526904721889303316961608906747600449776328509745008962410600331191610952359285854008473838915140528914649358896727588888103778374975264369881242023033835732302128844803086133096214730463196218300751981589897571493527106324382607059100156615079785328961536937508157523516711336757904173878106615839861293236844919445536661264231803276104890757502818281164902015362868294269830811054848204776985109249825266569786675268950099138832571136689310400895895247329227845944161517742498110401199786473865453341736838377101438539256616767494095580789726995938321346346143978530470208090891876153735706658639865792513517783598465624271196814906972819707694244418646678679145817026136246256358605784453410180538014105001462352097841419360994358832734895156999638960320985709623827901915129765674431681167446724512242994659590485356299922867154959302820874205277038794736783319960874585982617293096014844308863652205701513642223576379111626715594772461072791074573829111733614113719025787674231377470327099883200259023321164175932640974479106441695524131355381706688932965639485505863344300501877217074413683631286368378495487052150558662463023131208991527036453882953675757295454467662734990371343653381202117628930780724619695259512555662759685902492544590913774352417666916969061613450772933666645559715157700370878239724719826388506956408907678717059355319278432637958690614012988372117861664575249076083890964297522378752967809154091391531308957347510621901558192268723448959872695718763764561215188922880051383371892152333190762801199192376337809680543628555670905784972609835462700908884094003642627960829062105013394568885699777250963280872297673435739831066669832296197240607939822157967185052739765679885830024201705800104874199847849352879139109940214362316228822443622306416166282399968995383081309354334654518849894702080176551261868350224846542215033409891435975394753825033068422363773173822147258080185767222833882662177912105073767112607465987840376340031305481093495547792598703064183858725094491081824521604481292225440162507545244061897337086028256393501076240140264586469273793543038486706905115191369869687118972534953347838538986967046755796151623331238938145415580974938706498226204685576481332888732667782985903045921895810547705236645848316514378447544740144086485122838621090261971838976783579302855851990200144296540511111699423866150450618332937552267024)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421300394028661863290717811440878792538493147528341894491943645278,11419359170842272489374579214503609229007827148,7870416797987819178001300456386767,10304424822892346219927935495483601,1257849847316485728441354596626,4326845520656268923980413987242305988397314343,51428221703603322735682459097512131455236587058050020234932532,4326823742584786023537666192282773117016518972,51428221703603322735682459097512131455235701362106498390077902,6277859094679567257302396248381500397232363915076303991253,3451289536270909965509561935516049946414322401725575423567554533568982,421299992195987271193336023722448038497855765300562490823360033261,4697651889053760665361366255153866411726835664551746284390113743698382716716106808338525958520137421580841471]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 41861103633802030348471581405820394749110254052801820779008403918808982322354916891052290023858985110219962533225333876453690846489975014247696954710323820721292882632950797239083737735629053424648591404893322409217498062226598927866301986831555044529057087069894888924600660712979259260215683472851065699951226865358154690229110475075117759530220619231687565241389266284992943931634550736266328492198604858662657944307715828158261442752083118199890962016683156338590850151258358861371065848421614229528089127843983277235624297772962752950069486906395898388229210161339315111904248047543590580883949810354486447428102397852203319780267276344756256977135298833458419026028200080460873301491808201000770521451062498807242997668517555955726585430252264757816301339181015738199095878654198840341085276106547675244839839433465227665453314382566290325883690634514464505775351054784844099639778995561152076839127686696380998049739809813609774968698955648267450491375546152511691296096343667929634577305710078076887994892202218284457908268242340302431220107344038346267618341433491167665860000315291155669362233079624060503076664228341084678966864310682555802897683114818134154053431291701310161678726128988720738945644904371494764588240280575035197495476770615796656307039317685504636286730537226090711666123721098122725729231553658559903045820323922722541622114766593069982343811104528652791086137182891280479586809698643400509821737628385960340667529400137834649666665722313459336798360190240987307102915869959227209960481978783512572600841469582762269062566647682810674841978691201028359355621138021813285153304754252756878825438423926454113666033474594068303719144246267072152856313954592173761594442033975383625967950959313834637646752263737651973688239508916994747044307613381492360411447262995400840421909687168748575078027682075908806792963989892631333687890999792760286140255883110064825847436588134956956194889092539337910115417407562512370187402357475809484848154086957748287403466062343395879828248559090575370424269288198070653768678156289641992872374467423184906629318863866415130192922147932042480335746923312037830965610242631757857871824778935750162376442720214634275973037514192494139922497865732004648697148055023970854893551881876444522421522353585286746883166989051845368729476179250776709981913017584954885415819865459052779178722578789544133830665051121681867830070792430871736395363002303847655179801466507030937568923186567729324441334086798565096415540301405768513926069290251073980501455242245740136543185655988757504121020807166478742893321616344854461880954093045697103379767760321157291402250927738278509117121342513239417100280241420718139986037267889531997959510080635998175008227791149736313120695340677574535205267218293881517658526860653787680382660855381552658854065482198507884088944254130081721303241673243539943605387393965431854002449942997)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421299991999893696130154163232920276184506754475470872392547086892,14929656102436279525083733486219823,766340219020616945755621237404484738502167670457807408,421300394028652883824658050373349349049354874633316615042211689015,309522350427382513131172408,28272977366043753204274031338425040399748853920207715971898579453895946810,499301269460948690666631739,46051902915311461864532692270646143918279806461595462279247514194135528003,4103816290599479792122311665905450514641629764,309522645683327904588476997,1393966072005891289404197322801251133305417,28272963787327690899465482517136175286476963460489249008435247651656086114,1257883702847082989287178285676,305895129976414305964143213,25074467756769996547456131598178834952177739333294609036023723751745816462732578861692,64474454428924465145944010310200111742,20284737160649179937807856760140416,14050111999966381715236237859570050078838502022,2535602256193159342121871716999,309521760131561158234911368,28272963787327690899465482517136175313064931128048798562915667059125924489,28272977366041945104732091644562247257567711656980839954184616782610215568,85080896402656397139494066352808702610,2535609505025620475032042517139,299846663649124513536062100,33059375942923203687065,33059375960545186329244,19311171596153290128352622249685663,11419337386788614451940479583725704714811880097,224887063718217807947510435,224887063502045025833333413,309521759915348798266421926,309521760077478384851759783,766340220671013659875633295833629427470487299737432746,309520579377813059704205996,17243083784985026203342230689797667165710103701772446520680925418655970256191054492335,2535607095143641321729660596915,2535573241531181121590287446708,766340221518621646509531230720695383623849010580337335,104453505296935000058319394722166175735818907076285503582669220267141019620089746331604149114657813185,766340219020616945755621237400857960574777879887098562,359170637888283118385079827581243017077501369835362021505224349042807256429251,3451289524820274768001157533830099524546590382769268663448969987371717,20771713024061091267226200766689992,766340221161755290117385872366212607458549686093918925,24339961197672090489566136931365582,421299990822787447265766300516369570986385852765807599453399921359,766340952447851749304531910650093583432405028875973329,309521760077504773130826450,23041778044314926414897535674626771,309521759915375186545488596,13827725273538252973761118227024195255942066901,309521759789221615857087190,766340220849441402193817212597408575434163945511498455,231612119345788443848421232780379548164617943913343029713502175720937332323033,6277859074216894046853968650993667411452057681318269825757,51428221703616842919445224677668812073557835384537026337092318,28272963881132700655383593331035575092182445210241203296364226601675043553,51428221703621959245497314168672492424515016607829293547565798,27452034149688306283241,309522350283216752083874538,6277859081524625246404986418968603110689472733032171188976,51428221679671600450227645076539283933847124276958156558086897,51428221646745064330578479988564938721634058501615074779247346,421299992196029180119232397807408580585012393061183043976903275251,766340221607666738943858399409622996704208236714832629,6277859092853181001277646044630529204104653323360179761911,29856974723799011426673701659521784,23192507267426321483033082779444693820226414699350364334993633147297334730841755661049,2971342618559463272348665393914,766340220983305772386175007110603549327611527715009276,3451292827882675375463959588700157518172300953493871091624846693151498,28272990846013470801156496711434422271274293154764871381831399976371663637,309522645683363088961090326,278652987691171579420689008375436871449320455961190364004000444574560076706601,5174301065441922004403806398920305781714236299,22068380863840977312006823049835416,13751459631995238839101458031010272401541554308343378084473831964925027280145935699509227951633334,51428221535984795808809362856245890398226678478754409584800767]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 836148894502143111608104717030836191410199493612420916278619954567719774624116889909032605211917101716426490557558994650220814859362041721678293743412760945628501222637922030162471748086156256028267151317395021746808358822503657995853772110177779040278390466889994249799289060073362995347638685091869843135392610848537937992367968310540565834818253947716263213669810254720456914756167599704832518888834032895176819626602039428198668090161398679434235617960113358386860758326785027345652218305622297179702202982488519042540248671966386896755312278476441828854262238211367370560274714825491099328659396369393599475887723983782799508920245414173508489941109126952838496918701675639982584287418165364947149210294421896552003273696743784689299903570051762943751043813745386822833013128185714659729738677522527091421147637379078801256740867586313501966243621735729018542891795357678098619958407359475322959338612105951131263863409100248418129310814783225859732460992583038382528692679372682979487477011773020216519112662953259477353827422511681460186016434725656913736185062200847355501986395757519629549206553482981120646095982701242880427358955487968483612913401888341106548969053052449432430593146606611659262046952326686044292994155680533604168602739913895438112795668140282129920491355924607242213029649906639866081767420590456306669700735598219036370854352638676694189250836912221907263190964862522547617127563800220759307426340200097623823573069988075578559535527257304561977819893391144308075961171787621681853244427556992967982487794209076030246427537946848350900459475253713446898512368049916156769517759793728814983096932074201183759731631379985705621908137902402068698751520419292595526657292413845421243175749119861360059851249175814326868632739899972619644820199162127364192498924558415569398349371000739833087271683829652338329805981736738882574881891586296333125029689151724301541110585994150481407146563064546428977026803290094304554270517080670328753075439810944836039758256861239358985793665035298929663278811797426659839905912056386139285450520094410596757236729962233002621313634567809796219816994660240664308139646578320727676772188263540927503810331570934087317158658303555211767265559776424144439915547145376892688048320935356862369000930733830345956328217040621918420637075200525050914354582203620909365002235087792635327776014988485901272266093442525129363849025858902721008167847180185815595007835266323532206320838768919371477265321435253464469954370270038545462761238181649379141183567282299516217806120225409219055373982084051419851268962320829614603860923123521864771986868527959334029028654170571332794327806252545307669628178898171922716814006276409687932794101597238585197874694196622163823563444651100336021037100812054998142292396672210918589299398309999755633369393663967030243654997338182986304624690041667272185940899850365367463138033426185440043411617881464783313077398993142179815210055048836978897822082582171974361909787674368465847790906268311647683285752878803584977094026017511863473630762942457731333695832754533660)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [309522645683385090199991502,766340219020616945755621237400857961151383767725389030,766340220626472054522446491377328642001252712730768618,20284846164660239679069400882590956,46051902915311461864532692270646143918279157384904287314152138214130758988,51428221535984796031827711188858865045596876262835660532757944,170161387176995478250362725197010449901,127330109599733246605565162998314340400788391575591126923830770909095679607394636774782453,3451289536068963695418849061070049787020615642964008851134086338328063]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1050671120535872584991582983535863444312510483607132576186405391120506703054807982752422528220372386577393618701252821079367321379803477827545675611124621924390009704481155066838380249986799611322194527734959724408807238079523577210748179580317786806207366490657664675177939504383421185305130128687544960707036614384713371317430566683397446768864284209213524281435248056939287520881420109578118639990952900339426456326005540122257361457984004487960010835748420219004109252672860715341554507379037092522543972931324593329043486462806660203336586480377043346018328106177103098172578102647189309607147012458328228710272592375116819798494617705255059555573427861403196295828041197122137396316264036055705483929588947927941430597281847229120415448367856721890199712919606808306217891304695277463919168121964895909815944984534664432532622437736759635911725567381251566042537842149875596196622309251698357506081531119355936534948489986113098913626043392883508772763457327476198452490206319200271929453957935771010413712400447370452400341161995723219031153498481318400859490105223247082720264235467615876332366833831065149391995754712585482464778198520311521499727332678578148731566839965938628792368222361261310948024450035448082565041449448190672298359245614250097097828960301316668101046229276343386149579991795003242106727595112742146225906800468701209975384730162567217197236254421004880513858568563899363194530624556022904332187931908390759247135489744549447556728895989683255101299341514271817950635961410919249814344396441026944160479194991986413167033833310047058917498781367874745521869190478291655053981226844940366257802617681713606940185435913018231757059082347606299490148222871923267356929130323734202781364454355178113027865273204559996105199886717924032332758457409795694286679226978978513790172324595900611537942009473673211251996189949143349193341144623413803128572036797271920936271133681613128200020279707531214878259846252351663638304448121893718555402842949579109110531106206884173891347321870339932736589993762657463691669422346559948160703072848770386505942877192835712948041033362981116633883217994772143508139920837864645405963605549504448386205463431253996155026361267283430740250980288620147933758228500032332452421822764646910373539503033147204272875519566873876477038034152374050422309209642863397203074727932483558418431948159826709767072229862993251554529982396460316468032581002409908743722982805792715083205300376554473084081729300683815552366461382525685700469844944421196164809176013327904945100846542476647394016809968797982662222543898487201071089896272401383122549239677484925041750482184252441542874425087892023404315646730049443275492938919014592222167780615217409228209490423664325109696814510024056107241831037299855600146816269778824108271370510175566493056420814)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51428221658719147289826602842774273544407604602777462581671522,766340221295516209817901716339309160308013299779941989,6277859089198936269768644996501647263745645985212088890982,6277859089198847066787850874009081120872555391766064969320,766340221161515711391761089647753532678644255477741192,51428221703621958844258128490379324195573548238450579354597002,93547390153281424836346731584119933051783634892428,51428221703616843276273495365070650741606629511675330917218023,6277859095045790290975248394846382686327415102261339797225,93547390126058835482671654507049964457242177976078,93547390017165154511184233080716625100112478877479,34805427035030336991898036299478826,6277859094679790395439426289037851203386526048674991748908,51428221535984795898023237339219213859553908933269218605578031,2535609513881012503499825985330,4090256657201417734630576600883,6596627148105806263320081226092327952164299813952239580980,766340952447846273549235317695397487946545730594453301,2436527157022848325456063477559,573443832243791061904667529847690132583330338216872688367834838649388933003862536137460948999195916318539,500954137036069310561805299013702625376077,85080896402675740247773828800002209642,2773112635984218767575747278700,11419359156216626409142684623798430729242326893,6277859094679924265245496535594777860600538469273664403311,3451292827882847005975935900239566959309427699521106034846200491587442,28558900489821458297861330671679349,51428221670691768702792356229000545369834676863227271493367670,6277859081159249837072260689417681897787621122301383063415,6277859094679790395426133603372386430263194344409521633144,3783299521304600310704133355385,421299992196077077547686419868781234782009898056810312427730810746,421300193161397354375527246328930494518129102889932045533337794428,51428221703621958041257073447856563684416285063793457642223488,766340221518545432563936910999290698038433716463384450,32174923050122514118534,168167464004140318298998057034499405705,766340221161613716036991156558370084632748672794933131,112546911563829005574923748960090385126138565277585,766340221161733509387446940734719205676059932367697810,24989077542822864908524257444411283,2535592584787124941607737538452,217630704895485827718133653,34805486457361886379528810356422550,309522645683349901532936087,64475022564176752030557602448761730970,528174730519450320314204502567800831260571,51428270755453715244002201970593110714763878544713590570137509,143573987278232572819075323381236414377,3451289524820274768001157533830099522031591421929189733089461739763626,27451565562001939150764,188613680544789860449138605,309522350517443509487974318,51428221703621958755055147696256831629430675147857133330675633,2535609513881102568889398048690,7870416797987228882221728076183475,6277859094680414810847174590105143475064587765544266676150,51428221703623054970311898772309928640496624912423528389326777,51428221703620497208642098500857054245655117320512632916719553,51428221703622689461206988536205867003790628819443338788386756,421299992196059113134088127953539575615828413603134299271098709961,421299992196059113134623345838304310571225270841677859947242239950,500954137036049498683407419134532070324181,3451289536070116254798469921153598978443272522792956094779293575395301,15543226260446245638419836518225092318754872922290550446741851500788027718252276529150,4326845520656106664701166479427748792048859135]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1772377729111663768703068951217452184580910890474717192109010827881827828647979859781013397497789537150179390142736191208628829573126994111835537917787544386648822435652653344822370397705937487732899640816460177621879360682021128431198247596850288354126391722653099136837705837159868189196851206171394378490886331798472252399024373383399159809462829078764769802406725467848854843388648926313398327383286397956957491031057862294000167817563127220182850667244966398368983430723929180016726717361204707237249838971506445159281095475502554638748779922164671121705633692194170910941698046099005656731447162595553355327897282578621695282431799999632232010583094748828497781018566408617634318042373618398518104164362006717362191428257139180091220741675564651652433956085225707132355250612596031036849242197614519136693572576846145145994534352726572382419614155453224935197104915437139539489770505343455935384054805728979325632246606296625925878142705258744785464820425170517597408578640724879462736178935310605317540756975578873608261373511333468896302654579572442502308469091080067684593019332921029610633217421797463519225700377292539926942178657440512611287642270300883481612876381904573442204226522156719507144475652644899591733741867591046533696349380322043775629050301290382812758483075792991694399825218644343618035228435407940996370310470144840399530187227959193671774872423282629551430191442244821285821388338889177232299010761335542042756492023104341681758250676383575504564315544934361072390007242228347729036235169563499202118913578852541594228368529025294496809426051367880070794489552203155323465444095736886275790821008915222191973295682380938146034825486627787882463090185549300633561326751342059083069916154861768169214110054717998317760781581627998464416623781842876540893450198408782992726213348164096667174913884534638788081162436043905127127353112229285302298893340790083987945550861059641923768164864345967762542531751587315392023562503462713648249560665589995197030098253115417552841152718964643485966024610783976929654984818014357038224928519702064281092411270791944300536399135341321567086907323192452357298019382821408002658088832215749461790480855782128425998505360865640606414192011578787689880996604789913811991593702306692755800805532755662650100762762683235230301747607196329820677687465511460714407781926938797835404454770290718072024189027437655423427540209682319150026468874091031914366535401237388446077090603282468325336037601847567699538212801929350284118940926124433108524590223789835570063674857467530667382838521947053922537733417728673051016107284976707375887257557687756841832499893548379078374750638910438633028378656249873164808819193165332592568952545117579201103188366034614177268709209570092201715975914963486942042157243529595506831978483171294713017550210482482515860831762406569682329756139299760025202888882837025844558051097852913492857581163245422545089613527804630439876387928352144570011856063444071950716647949535062644200019770627272343268318638484867312043926054887914042192214310858647980299966176)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277865082452845837781181598808863210424537394314502387791,93547390322076765356791351608886425825382311311506,6277859094679790438998227710909544358444283414061883504788,766340220626472071138202096784370400990362110453790871,421300394028679822588524980566026520218446675175661297334417537177,1393966071600005408008213333040747409848476,421299991877276095391380332247257660236004493401173876000794785951,6277859087737434610665652121338932890801455221694252365984,51428221595849730018549648744190856108730620212853210911258785,93547390273060817992517070723227794867781883312290,20527977556941898197378797335853221,276875449691088621100906665,51428221673687847282420723311586510386973825129653116058908842,231612120114239083567838948676779110168112169937396977201229048054011391555758,204710523230803700404811102360695519407,47377038213895250111720165396203332805149932606460379206919166858776688816,51428221709602788384358643824512428571973812517325063138752693,421299991877276095391380332247257660236004493401029681629896030390,10385851581424229206165167360882871,71786750255154611412483564758382327993,766340221518327634568413339009494969519768782476327099,78947109283297114180018517835436370923231912962025143216289980,766340220804899794182174367051254997555130149581273277,6277859094680414897980728575485754929945488828783212017854,766340221518588996017656767939651310959123814336346316,3451292827882945154547375956400269440972114359194017247978765512521936,25475914766627096899858909533485265,691534861416281069104358243268405186967763,25152030183354346113871488442218710,25151990540258574163035410297305303,3451289534463080139804695753098083001187855408508182061011000589203674,421299991999851780262972461923779955535339273104852943487129073901,93547390322074771514797674235077070114791890794735,766340221161624605072732577069179866018001386519312639,309522645737428285728438528,766340221295581536056982561814798890809797837594474756,93547390332957825730286672944476990420837212010757,93547390322093380706738663057297723413635815619008,33059411727627567544770,7870416793151525603732425051781574,93544713900516082539437786883512898059084990396872,18824225398565276443126252037487050,148886355555913023918537287116444809678,64474698045615839901303112747602196944,33650680702579786299857,766340219020616945755621237397230592820121428460059090,26566248156187234843091,2535602256193159370711052892629,36454117244881982011863,51428221697617012029175080744549778915777587474803367183432173,380514105498083877282787256881237535338652413925815904300790364403438358820470391229956710246109546354428849030314482,51428221706615114598898025266813647321145056640017890155346419,13784834429431503059138880245169171653332221566505199668977884264358437187647249473039575768939004,2831116609793252134159311862725182351101857263104292521361526155257059706446461437,9991724854880873244793090530005944818949995007]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 276195429417555967219332584444633074945517410232073353138679991990888517007850584231730662603006657741167298819434120167290777108140103707045152983953476110738956743032602001305454113285008065756759242904767906630655278883994156010331150865074694009414123096518826355647275627548211747449228710489249849557307720805139699035488837545168614409512711359013858811433881344285673530940284310635966522424739053460762323877983952654176343441706286495633901516678378236310865647739046221351394218804002434883501627678098037585881333684540833875512813248421891161529241108292007157442155979673035493415491650853308654460589278195437971749365057317488711482119940042601138535392194958072899809411832142955708619493826807947019930714140654290240601644258494596216354713713754283070318700720350258411257312587203259403992512811651570790099241294070485340968078226624637265882511355132786985757195766028452500390612411474686492720340019782828262007025751165579456259907182900611700657050053192941924387977880318137890185263329555460674287835560079082172858684435305518203386078691217203309516109628288033205588410311869508391048866496472391267670867688319100395084682132702945025352589365370622681391745232695706688769034002926742265819176790937977653549549324064874703797213206918000918756072811394043152055969674532145579651354169630227285257464080177069186541012148539016714253675720607454782355549239242190638250095364308738162178745794659201390301776526137551908848122903324713286577452324496625041097753880757774689395850808387831050902129523580384864675250571169806265004975227282230233943362662461931896041305966000361082601866355534115003485454018874963878110505972449805592276740416752781636308125402938393691127482789359197355450089777181670801743568372521249117658214216588035043180815273191726092251240490285281805325459310016227573593704123232276976421178826546749180634053350169959380545337243795439144889744909046397972132563610088319615917438879744540017875126691281839268420463008864613379373526210099220585350570860083427469589764726109864640754870266488639669070859553136330774190636621613317918401724304486332499566338319254071172608381419020359797596533636798373750579178563099855920336764407010434391030959157858140980729225629401201363868838250504604246170714336130982807005007750109312392965487701775729421933944977116827372608475019815760574116697884605639422596114423721848295486409786198447443433945928662153315761152574942599808460506874369919735694062827610185900342427602475233336523397155447795229064440932565117020431747642320787243987051987988206604808063613734022707560669151666071556424030288958992080209224335775820872828885881197798845175167920437220854230132242191341174752659767461782675509413985973905842828436860626010724298392563517959721807222513857256153862529577897641223051316826209698313996890373374235941742327197220340681643475559997190330448042265912713017095211905621136725264330889816212528177379713693361035221580343774584512273553227170653904263909742449656616)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [766340221518501862463671387328196430058060575391005185,23192907447607228483206724009199803960072900792399338868890208301674810026878384781826,93547390322061478829132209461953738337956505762307,766340221518523661803207947754666343034496914839747077,3451289529440834676389733489785779929775311534951839876501955474536967,275661653156300639505398280,51428221535984795898023237339219134627763436510354240790247949,51428221535984795808809367509436430418595205090253052348611087,25069652535738706398146673425037840,1678644974608793803601252201051058642766303016155197520077372066030887119158439416443997567505,18421450109367996951436727452038513029711051282,286549955661304589926709779,6277862089297046792441181480064054927313368830807436343828,6277859080063614290809977026436902883609599821672456305173,6277859091026214778839196872403499781045668567624831384086,6277859085544468460030919758872198025134362504630428678679,51428221670692864382945557415441863028521492689162555017050648,51428221664706553676438179062479569953715597440651855321020953,6277859095045121219602015883882070813247700886755452041755,766340219020616945755621316648365207062996703734577692,6277865082452399822877210580658217879287770368974358493725,766340220983338422877643762276033227698630491377416734,93547390017165154511184233080716048621767990065696,766340220983305755770419352183540743736317041629116961,93547390017165154511184242754041715458421546465826,766340219020616945755621316648365207062996703734577699,6277859085909843853030091876218086287174145420188098148901,766340221518501862463671367518736326305002084607113766,6277859085909843809470625353550849845808604589168329931303,6277859091026348599643941668347402495152203302293521218088,6277859091026348468975512770707032525216354048494528018985,51428221631767594257593918861964555123144298442211235517348395,51428270755447137773151927342271463295920243082861005225245230,6277862089297046808774735092269101173555349987532310493743,34979134528229899418160,6277859094314548659892846603132831348403868695984084793905,307103758846479370976016946,6277865082452266018406019396919368664978134478805322611251,6277859085909130169290718761405274456581898684875264408116,3451291182377995370796067537017569950539768532639435300605309121903157,3451289533860478349254657753485821648904044512266402738798442718083638,766340221563125130932215553863469418825174440784607799,6277859087371791570599179855704786819223806033973646899768,6277859085909130169290718761405274457024818701027897948729,6277859085909130158401018405937351168260379359681175009850,766340221563125130932215553863469418825174440784607803,6277859085909130158397695173639094447793341239456498891324,20528215253519584936564141585775165,6277859085545003705138273847502671959442874659848029125182,766340220447891865038781149118610547971911101634492991,6277859074216983255279280644211334569092446391029638806080,6277859074216983255279280644211333360166626776400464099905,421299992073447497243983889240865528387534928875137933202392005186,6277859080063614274476423414231856637367618664947582155331,231612230582600803350093962486365600689232342357493180366263628203936265452100,766340220983245866073841267013971189805409050423900741,3451289533860208537246533927411607526533655688336947421083906829105734,766340220626444831933092766780230525430473082910980679,28272963881132700361132476497594962446175768312387813561381330433802156616,51428270755444945074539466229085797431293459354822746639612489,766340219823470999480329369168024200843508105122331210,6277859091026214795172750484608546027287649724349705534027,51428221631778191571772155628626404218594222013010089684417100,766340220804818126414113341820023787649346525210524237,51428221700622224993976870292757297957667238862113868388416078,3451292827882945127608246803116721520456154665637234270850293872376399,3451289533458645761472103875060412625385671998588312318097637393480272,421299991582920203504355161583480083203691188189806551946947967569,766340219912673980274046193721753308833857667996498514,766340221295429076263916315918394175653891570050710100,11419359170842272370527497968508797301361654358,6277859095045121219618631639536997876053292181241537935965,4129911850349087022102288153187,421300394028637914394806776294368186215839596253139553229620296435,6277859095045790269180561156251393961865848932142088370933,305894244352561382026787665,93547479546820344434564837266482857929398208346986,6277859094314727065854434848117963634150049882876132637547,421299992245069038888799399432605193993558072651383446524611181420,51428221643750082144890506616238753892092480056319694610283373,57423921813491530584539097889825113014892340316393142333506406684998530224961555260633444888550611611346087852912,180778901966335336432766123492327701361,2297546662587699105647496763805148471669349529866989622799017835732316389665717107,766340221295554321442996861447217058264045657819626362,1017791214406245908844059823295175359290639370769021820,3109858921414632362676747090813,25560134979826428788216176978385857487331160316665700335259539658531245414729279912831,10385851600773387999962795708038019,1897366481680698932006266738936871816995389383994005395635085837546728502028188563,141255342366597334657779553810822489421493880923054210144068432948528062101062344494955415,231612120100762402248180490359200586503309702192420346336233350511985916820377,6277865082452846115454916319712641012921165469321896049569,6277859087372148447856570794495236375684093034657239186342,766340221518523640535154307580397982279950287687564200,51428221535984796031838601553828370482683702442889022096980905,93547390322082746882772383730314492957153572862909,51428246235525059248881702600495136237417919098416919529634776,97343137982327271979851783187777588903940488433791627297825710715002803621517181302302685635992271842,231612230582628776927568422989082235165335152539523581750203989091567279717375]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 48836667471726714648118448318434131751711788940270722742375546381935500878851256391005193787551752057575742768252308614881290593587552768217982200330187710971406928706128109951640934393592397297536029919800629453350353387452783189050314207339321293669406510020525393486257818098474676575365140280028288039062644668680233694622799303151287886561949976615119191168049857943714380818650981677230609140289254919815780552006189661158214816612136273211141619264863175899530538935362367845072469271405333339012754202424873998281220750155113253123639614397976131070873040651326518573747442601803979711431213405916496778194416660740883761413058276160604828015946011463461374159568317873501516446287092171782668138809747192964740881967990330851803834857759483224448136554610969511394651185533663501293837806430223006540703222387939869745057880352666493993721347937019366827479071078689188179197955955362875926239983615319794850771777717760318023943208699525361276044149060869506211811165166847190301472219145305943420290164751285264107977253709272190153372248463429555225837389018359238400120847637504652544343854399553649383642096691794196209699001442559269413008183500810206635629357592492448590929407657031616213856005719896744886454868541736476219134876610943534009227809799621036434149962966865524932670855116616714699531894373838789941825688627668009552117109353788431195591040644274983650699061567736901400322331883764501719099783352817725675099099456635401862270258188655880044861624771182112526869440774720362697754104902989641221006253677104239184603757691196229791091025377598979149716358635631260308904539981052475682022663547548434129569587771429078375753652896020873856619569863154627037464295546808949266479234262018438954924105786431828402601724950491099684609828658894562746918247188548215847047932758087332304309896889725793922070321806802531742747268829531075911047122207237946863323854751859983153697227110789475959131396972816583065144814689099979123226725144076267252874624741864212024453919642545332294631102100721625082444242893292461625202387675784528689089574668799634203995417076726627478183286192789083314812069107967514690361176120084025252937026699792584337671402320914638118668824371964786419942313775917694730751232982402420967273530104492696153166322528126773994223053396413546800017587835959787800767367044172720205314876445946569686168202045021823011974666189836010916248970457458025960200860663406844244579081209641943030226967388127008732974828392549541349356759032085804590736673703765792030909669058981419119838463467245622007918664166540183736193591607161045751886027507695050904820686076143189278883565620484990468956234792097452729064468372145297974079167190798488572790942725632315970927306220606742224941124475652061585476526696507698328036091795461544821933691316091717666829509235281121394134303567012220464205120786706774625227351739030348258934988008303651085137133292009058937990434184127446027127252027228545705779452257083409378313191148528673737414683137895522892255405470551600037060558626425526667518634007012784375813874868913774134281759927931402718888267027629736537527388933646899111342270378573478753478583578145935921842327603256456488822456596679334802433750088886649704754795748026235613343412381628077120103227646546)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93547390126058835482671654507049964457258015964217,93547434945329947373318554195046258523508970273850,4248712981639218249496684772413,1263089635436558642002489280615545497887262574336206838466769771728799552282047510914065906750,4287456697699867585963726076496143961725089955829870422183689394408445139930693609800537353333115703992207373408409893968,2282725275165322632633279677724036419151898789557602404394095184281813283110468699,12750452020501412478154797050371389084342522385417579778196670488159825293871511804419746358770786,766340221518501862463671367518736326305002068769127527,15543241093600097293103165903819611994019939980117944664869113483162275816453967625320,1938474340153106203218856338256224802454633,28272963879484985405695142883797178378048604874241649931939437252479204467,116208175483580749827564614896667073180111574775245584561997982195288648239611798640105486787816111220,3451289524820274768001157533830099526250312803984594752135762723093621,6277859074216894019630049663664697735903261583499385814134,24988770498633535441572496197598328,231612120087247863073420732935768102009220341615262124019630071492944050568346,1350361404509928222595277597611813025660061,766340220938731509230765421151814737914234057141173429,25680462072491843960125,6277859074216894019627390720766544397253399036582430162238,766340220447891865038781149118610547377288599351770436,3451292827881547359960063133370061228807568892205529008103450765344084,28272963853156109509947257760952223540976551525113163569005905889705246090,17282603823243938782465081954057612,1043088256262181233555917752483419693302111084726843810619410561687580559278973073268512046500,766340219020616945755621237397230740394074023237434792,153191100047897191948769662345482921452636559064826098216260146459249418735954740699250095,11062160621754727047984695495033265039541583282,51428221595849730018549648744758832905902287074636784549182906,766340221563125144224901219328242542156951276169641404,1350345451258603438862982031789421257964989,299846662153944838736231871,28272977366043350979265606231949204913771407906212158357419857772177833409,93547390126058835482671654507049964457242177453506,766340219912673980274046193727799857041850416848387523,8544979008233532174313073807284604696224556940948704638974723740350249072367635290677103116991990,1043088257841007345497643252572898837379080463926830452003031493673818494813098002456465161727]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4087069487461111306727875632237763380992146043352277214562555022665663307865390482804008688715019896545298037532872702485250018177968545714695769727174843644468258085417610678107830867023809155652595252315099084306218096371384931827135623636131485115545933234729173758991405721593467736492830599950563033296308979441823788859337362260888022373828062034908915780797023951793985986144248207413139835384281043145069678786771420850340325491904369591204616803595870183511908970768708237470154013878109660498535802986179495638347600052882847851044748325435481971759490952573670202629312324124426518070717516573918917911342523624094447686967753272501456287166136698524245822888269597549850137851409391902270517637297253440035217706430564011899620592870442279931768002714466138281245569389560027221783604163582793606370066047257539271862001578987119609950975855036370639156634149720042510057526565771841012642828396895447564151491673444748047459871660173276287846599098173813517012395314853435333608388772785913529879549850740153194397352921086754418135751850132012015248556839582113856889402247986099553519906093122445224156540117688535379396677317833871367257246774508449386137238586992678235652302004340003645589981626223269580626523000356663727386266628657239385225011898011977214781764063920379216887243567354855706991124610004974094615691440189651014237064204058905670554497171059530272784811220516935931374784282504121489206356140647204089749434574132379376445282171191411262929451203398842646062135510978760334924636870347939427597511057547969638241748355636892726957052070776394626992168449986441369833787664542033149963102432702299177930585972480759763818835753135720962173542799233873072750137541029975932945537275915401582277623264250821004265624195315407048755537225521736140574287318294677176448812564472317939768405969396440766096878858573592772012665498809244997476735429530587556074359998271537263545220319972662666594033536813262160238184459573565830098589896770479109882207761407696754300789925872941413155986328228983550025947877613372667058019506694919456506586266722644807530698923275133293552190849621058548767164520845013685156458987004876696863571159380561469040410278664264029474994919213389078100763458215993658709478355785437146469937406312393956810192295086097592494557667628362784579715459903215308808365049323381361462745059075591449177489325051340277742733680695217162219635179237430783139356610325339044614323129559853067032706311557486951060194439108517205114398614419078547608581869690969360052228456710146988711799099387193546811414118128462165066462456617790382779183606496209345485561427180939342513952412997232050837102661664953063180984788045614489733149634639602669520445132961391068588287210527307697500491020789092330536345727072537208176155931606164518466884732214674941420377906503958705306806307302839323278660438341150684678569947750028160512366523140651419009183327244688835392957502475711332475137289793193779438954063840302681626901791250133883633054425249)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1219692975612000613054805215944625529601575,33059411998108501720785,6277859074216894019630049176787828413029643241553776787176,11062389270234810082293889465200417185637023506,5670102022559700575914981886941707485210974317067705683944907402791284658941821578769988364611221204062584607,10380605091433518800584144880145632145459671058194849505898276177451550568998136139656937249488680,4152253086732511729367032282123535534746228555519886532831316926054191,93547390017165154511184233080716048492024544280466,3451289535467440928413925548124321487301075941127288021422806058844055,23193337316692597140548180938905126366082788863806185780609218589786257533206158393244,6277859095046013292966100074687855565290556572466184372129,766340220581696336230370555980238622167674758838796227,51428221535984796031827711188858894760997064291383712315621337,57052578430268371675786508246762256141340085803738777454034916,34130868042955912964737862657390414653435349998550572060511790673523963364860979253395593415364916178294365824092334444396543]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2497575801384785133876413918592269668897961502258678032131808185100825349329627670661901757117808192254189024964006361261029580351257053189879120384078036978898081617992832847360350592142052446057196812135623046654225679142343801747246967325821376808807083592596694732630192644532818764312103747222304707591995420358583928344290985400985844391576395419971113112421473177212008021383667785615718770138670768753414789469588646160892783336801204946049180048651883355478681161781453713875646214272874249617000936673037188352395637211572384973874045524982898159416504405612011845454959214245282062499524481777095426531346340017363745591987895369691182839706147619856708271851046879523224258493440293862604463264115211481581915686995806241334077625927753832515551711191565008747128326290719715829250567511028079504780227773019354464717794413507223997989920349356185877159462055950888842248861353294028764664219063286730827882775185848575571602533189325470756140538935323059470859094097222498458061060189319885293839353193851150359560215254900259213484687432754239832682971128949116798652589739934746868193060544716245506922630954432981244953623582499477237475064506522746111314473114560254911020864332683759571706651195068318903013081963549868280845358721035496480722988958115611395713702904212352214961553520202945169114740248631518229432915615138803692042282659461582415550183640530668492297989966545233175039800359353510031387883205091805624993233829835129204458458274500464733492248214073675828941251498910781336648861444090446319370893897154738691086873311310685623091595948789117973714358713703504197345580718225226306099415626792675576329800829967552369727770112362951116454511997468798532425224537447966786593711976015370470051905987366986398234997115180146192446292635138329310737965049256317822061729714675487721646270282513144081254860427865942170742047054409102104294992195821627632699502989612225127496793085028339922731268022902050341664783517740734202745103914784288378718823944425458439530501437884593297562647113344723441668128088503748613638129370924445787058094716959447803198201973386099726693428911032460376347882298890582389038910733418216334058352482320965300838246441539999104795316680532995951361643928620453487042848482747827049337150202238152759753501010614655715443782959525777685672767075736088442582993380435757592275544511943462131864923733381582862598116389918631299950614565244988214507866672793748677031897739304792970203320454014328960288675806563396949729093250477832517071380611597252978160222604157839349515874675141990517448203561517935482697018604604014567590723175248023185712255517637637281049305505605383503841234700258009819302777616341378010042304780195909324042254824155938276999196343731436219664219412965872866358781004703413416256453763489645009158946597617585101215663294761869250154263306837097361423754353168)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [93547390017165154916852245494481202988014995423336,1556449671666060621696446325437027554948253509383964142428632626774387904600605601754656161902,766340220403290374641719902835539110832121631328616559,205413560973113329857380197710864451686621698195283941791126592240591531921796943430893693,28272963787327690899465482517136175309076760095429824026723562037729968255,93547390213192389468072075422034618578987745198208,3451289532052403318279865281016313747198370019063446472360925521952897,766340220626444831933092766780230525430473082910982278,421299992195918419850710704926819137492344186862629879122786697457,679644810395358705577384701166106789522984332884822313173813739772,6277859074216894019630049176787828416571544292458118168908,284991109864744333393813467397864733260543289299424065784481711515357669540195,19125370347572496358604029556627413826569255249914764974845145258674848679213962510700,45499763207568216761537911801663998239564407547544518076349164003528458704,25074467756769996520486311501679986750732862137655370930965387725619308485082134888933,2290398480107517643768402698110219505490081528721228833464904475014090203257108397403880867180998775242905741946242945827128467866093,279600070422789815677132470085650473449798236267596854424508337766737529830049492563647108616295116217498632685999528356707484159]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 267222953934934841335212774208787713640339015367113330116105313273987704911321518241332063327962281722561690256928175404604051041894111941095524807308968306363529964425163848589612994970003214490395194883917752223425926283611497948615189542847712855581807302550868932212244055345656279609895788807393840938333695829437102295641742905761355702544565548808843960449422597769527671626394291251663972212520991119768629176501084921072946251295396484202550204657588789216801028259219342071503369513408577279873852427638796699771106985658215265774216191685106468523021807908483826807283192147494957073870608973463955619207440483099847565769812605322418998760771735512695249243655688375476368798720951357920595026476515305278965176470560386777276539109619932409837869682718334523975100457952571773463301447584149828230212497969448963600394592268292372298137213904856260075322181777345031156589482748029545664066404518294661353398483087184240612053313919602870640808170569091053766336772882825641014953490118589030601409189395470078172808216567145338604466818089997263199189062923441842029613167339410181344006798047880705596107443580404696586496163934133318350405555885007608214391233234012824799800487771271042555628594389238655312723400551678341787657060177195476235475168645383569419692886841255023227608444380459712601737378071695229480774122880330492243028093629062407086316358153795937626628579301464512002098518662122246276518495369463070651868174552093025855843050397594629403580921956860151801446824226548441081654343277208789204007125363641435033951598589992695649062150166319958762365491653801361355832496277933519415467307428412763106552866996659556926945943433964443449874281105551978679909372546623632989572724107003787383495122116479825308843118599058031766979419004151866652079261715534018019982108667709343395784960071010361119202998948403077931409759967730359527568752976907210447599792139752873218412576775679605729734547739182330714573459006591633771849613317094762471944640559485209664486360694362563524781556692675883331241812451758077850460371474607632091696208108584005130834596385079537708216468269082608802981970971620564631253853150522602302472672160682936769771653768152148389789748512115954256682206545745559359483657514693896562893096629823698502436356455015636397721022981720214867130580721587938850582116134156873412949775092653328659464930785274108653667434520341460861292208829081054929992627535466582393650319546825214025690618471807633986684647747871941456052756900993531316874375270402829182010601702539458929282087355517941331659791436407361840411058915491265913135251128868670547946337312304877967656106721761839909312455099782265131383489893133209380639934901892568971103887790663119029607032281420672375401267604885085)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [766340219020616945755621237400857960574863642331890314,421299990822787447265766300518366333914482310429871580778470228767,766340219020616945755621237400857960574907622259999520,34236113169606016660444390234427892701164197704961233422545851186651677588,3142414595782897691502504609640555500803342246311901288711004547921792702883120040,12283131509173332166802961783276264742478241693492162752295905813081924220083684835826593358922722,945175227477357170952660546399418233551004675131132886219251457950604042000456067827318814444138659745870928069954004015637993081347666852004848,46449475768809067051137788601635478837978491551138559661333124979714887148177679320274054426232656388888694703103]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 459586465239603546011567678534752636212416412810188856668409083218348811594503448688290412394636868044398568207883312816978678492900959865653537215106517700709166918013895169031337860823798258963571057740626538276374089762285399334716886031772636193133614882441565582707351794149369708164360395461620176596272473629890039048030803884938386450831079748911413329577118061890820335879541298057865205229465625691883661084233327077803065931885105761585003172929861439623569311023467682762397789053599250639731518298529703872980987252077536572860762094029381045320166790874189932829447213782230969624183751523144890538947844038061341505741237019711971641311671738543376691971800060926850833768341308228860198298643191435633454276771520151619853547363619058836042414665332464411519020424475408171284984232702281059619575826086247884216469757244440105869969595807998603522047926999170675598191079468105706569876862921551682061245541351021807666363951680130063219733028673980728340193201063531894165991243002276327158218210640510345595659480106522114104408884840768198955640438132861336830404218549822997211961374375617171612644406133334931802584768064195426670226787664956605071718776627491655422077791675383577134008070947901762322636957521891090027379049716060095625516346975961722118699176745236373968628802696595476892643028762748017538591975362465138712934671649636106327150512991220012813465535076952776084641274426994576055121924573119252889541560263212586131236479667171830956429677662724743415496687838532695360073274787081793789311756375823405179877683515024948560972031803125663397547238467133364734307563968938685188817112107149704737449958136813261882686431221279612687121435908088524588807491088595351120115615581174856222015743482518022991011501068543536197314893851037443510953244610884861676079003067668955954793791113505398203258681737802633931667514651463314258410813257309223662410780022046637420043283958745535545561109961348379006749782935280435717447239774344994526741463570071840199832334687028430348614352773681003302564507693199514847210231517688257722229334002132981712273691264046280892715552516004770398341262033558774688995331638405879945605868978815646532160779860163989767157123793840011245099987179768266838393122534778526623343883086576382817047886872273953590412867372944530201947521391349503974487563442037750395039624059042640410643924732756470135845444204666536510704050350100271527212324817600389712481590786987761283656190354183144131559548848794769662194210085294620778544418132837844477601597403803355609252261721824434516066261857598208924896262324367602856317898527286893536567287819384864386375087872733142274799274202019652654350068528553667366919203282955537064992204844259686103356982812299549740947883227629036)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [309521760167585559623288149,11419359132954730775291044077289968141537559948,23041411575373391781799358620026254,6277862089294994889740733865250995103853569996545647625615,93547390017165154511184233080716048494224640787856,93547390316616960958397194046539744619032375936401,766340220581696336229964887967824857013282123553916306,766340220403290374641719902835539110832086435413050771,766340219020616948414239597198331635055402857421292948,93547390017165154511184239127264256665113704711573,93547390017165154511184233080716048492019443451286,766340219020616945755621286930548790186132966697026967,6277859085545092957133686106273747372204385721202761188760,766340219020616945755621237397229412228500711048496537,93547390017165154511184233080716481035519924028826,6277862089294994873405850700511789941842162347616876053915,51428221706605612697220479863876677292074080090291184770663837,6277859074216894019630049176758074329724198368138325083550,51428221535984795898023239997675215337742115114287428355671455,6277859087736943901701187959469092269838231959448943805856,766340219020616948414239597198331635181639989114619297,28272963881132700361132476497594962446175768421339835202510555545846859170,6277865082452845837781181598808863212048049031184547235235,7601944222913829354403156875902930777652417352716679693732,421299991582920203504355161583480083203691184205291817627175241125,421299990822787447996606382060954958358973625210607580894792959398,6277859081524982085554740108969530776757887197728661489063,3451289531047282307107677483691868839576397233946900154472482521007528,766340220403290374641719902835539110831991872044189097,766340219020616945755621237397225869246660668298315235,766340952447857157932273094863409252154934489280857573,766340221518327634568413339009494969519696196722771430,38483164275128405901961802936407075253928311948613108579475159967406994567507827633075166524572117614687941346815]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 49518272630685748039293722106150020234591024324820941024583051491707211432055896123633278384103171684702539329267723203510738669866907384341819276853591808413962584717853001362647303781580483436981800948041224203283005079650607874054354215372754452276211783501101532227365487673063700140796420667996258876068944071875793641486305268823351193540010635560110695694101354729958599941967696702258662157456070675400107286877168629419417807773895240695646290343867210792196377718851467470203881401950577247679926698617146574054501282518675014525465425222029634129213028902964641003830495239194934556564281831505873836638162576153473316737901262438239565035257441437605674187166854859420752656074010429846490739048979427014821044322044207707514423701633223766604957045549333039456175968567759150205532621898261535467050257942646180241660124155715660373161534756999962165814088573072297755899650126342152524327845743226743456520741169744391140834646353804327974156630680655604160567949619172028197754711750080549900871977645602631070376674627712970453583389368339944274781541936360363848549355300300521678762709479292586621943654834342745054541866803692467431360986171473374258946540431139122784634244523758682846922574024052169951999914113427891769820339632673796535457049481723785815536628392663836567393259025816462615081292796483147173152769724901977547353846551970375733418254571094596816313965444629401829460850079052810629207833322568774754934305970864252058929015361882075368921578833557186379866530686756895772981849109886512115610313790039538766076378988197040196190031221178748926881018457457752279499013676171178955790878234091257654523231934935049502817111195290169304052805143760264013328035058684348936599080830104890421791872445886383879519548429058906187777246892082044508289156787243997857897971560640901680101427220806405556765639801443404347587238073482138723114416504529487467488263274051923200944167481852027650489497277157716596334254207440035243775867713919044703521414270959866024978202249551622486539541554114114362870652791807456025826765760402988888526355441251686268042220253996336265875889709242744081728986393698893087787104962903519702593900306768196012619323208169207682471276686455758041412949827568105914994289400941966431387042557458811958849727515755910183188056666367290467807751935725833656355695709547587404607473766264733176787466907605023415520870906270152513543230431697398876915005531973673090325555158476667622141151388957017619316731159495505072393720278330027497264620352833947524502975161558350140349672689176618134640739251515629860398885786815794192555151043740356080561194767745271770655196380983662237125738975171420448111688736547219997872677006137866882392343385549817834875077963842640367128772299957306504605640118295300220230836051413152577236561901857759703233668741273517883165849227369855255405843788591565166367868777917646438816)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [11419359132954730775291044077235845763185985326,766340219020633283297079798029495373902550410320332591,766340219734289800080840935750947169975686363409467184,93547390322061478829132209461953738410526420682545,93547390311172443249980885046624245497330715510578,766340219020616945754728682625278023561871252576978739,766340221607530615362779220490881662655390221887784756,766340221429331548776773285045085937176735284618512181,93547390332950514570602240292781725788969375549239,766340221518621641856827537857875434166831263304566584,766340221429244436490841524798439313277232751956379449,766340219020633283297485466041907515040742470611289914,766340219020633283297079798036749223968105981326051131,6277859085179539125491861219869290400977368955502617872188,6277859091026259178879109159667113873139350115783137740606,6277859090660303950172551348707941225055848642808569841473,51428221706615844502141352582001575764551327643487576807622466,51428221706615845215923091947074825418115127541794075869628227,51428221706615845215765198934981516293694312368235144998995780,6277859074217027856772336323817419951825410319895498508101,766340219020616945754728761857068495984814835680069447,421299991803707324116636183274731184003287688160286194417178167113,686226828624478904374430958489271162722717206614620813059382953807,766340219020616945755621237397225869282702654356309840,766340219020616945755621237397225869426831044625745745,766340219020616945755621237397225869354760249468110674,7700023937529246241338091085640550565404016669737280784212,766340219020616945755621237397225870039307393902233429,766340219020616945755621237397225869246629877946042198,766340219020616945755621237397225870039307393902102359,7601944222913829354403156875902930777652417357121437091672,421299990822787447265766300516370220271124705890185725031824017241,421299990822787447265766300516370139072120536012556234008092624730,421299990822787447265766300516370139072154386525801262780856813403,57052578430268371675759284327288030463865568861977925951342428,421299990822787447265766300516370139072154386673411281549873792861,5783329860094635023403340502466227149065955754183633837314114822195038,628634169118236692899007037099763895117647306576001660722200889183,421299990822787447265766300516370139072150765356260745479977879392,51428221535984795808809362856002214242203542574738705558194017,5567650286757429905046004381770070103676640728610835860382750184523618,421299990822787447265766300516369570936867040497721386947694085987,3451289524820274768001157533830104844461033755805741712928638424106852,28272963787327690899465482517136175309738534555981400606260311186230364005,28272963787327690899465482517136175309741130734126065256498000495754495846,15543226217928285650995337125370832971277032434833224417036143431284869315546296403815,63078596096239585209041642173567390223318221701977848650057576,28272963787327690899465482517136186214060560246722739982220600311370106729,421299990822787447265766300516369570936867040497793444537974048618,421299990822787447265766300516369570560496999747215543589484939115,28272963787327690899465482517136175309740562826657163009726107982486095724,421299990822787447265766300516370139072150765356152641494587066221,679644810395194080205811081759041760702745155837224771287081666414,460792704271473676599200180478914143540055796654734811148814436207,127330109407004545111806366269948693030042857022319801101002265831003486240109017732925297,3828733726726213638289981908657303925227044906101790235751568544155507,421299992220597001449920644346288474621502605141006540041994553207,51428221694635550071726137444572681420353467024722814733830010,51428221694635549893320175856327696288067720843535922685986686,6277859085910111418414337435821984018672111751865705351039,51428221706607074511084578429144935427983425948841734949226369,766340221518474639874317692441659256336420739437217667,6277859095045790318201160818510922053079643214453497579397,6277859094679968670717299108723471372264170507538527864713,3451289524820274768001157533830104844461033755801018805994014768777099,421299990822787447265766300516369570936867039907425576585230337933,6277859089198668508369127937639983847550344230134315927466,766340219020616949078853595090789571507295390029236194,3451289524820274768001157533830099524709196344469421658650008659740646,3451289536068963695417022094760500377574048450222699612527529202337770,421299992171491280839952014059914822576143678525598116960910886894,3451289531850751329238634212363059921700809021861392017364326785271807]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 247955939733108319681053393974864827109356813702793883097957210585990312599254733485373132437953370642338427024865361792878134208792023418111302026261228454775905043607443945273297008150415927267676013477451639490556646193894096109440762142618609161144738160721722594201339498974781375240128220203018952354856280971310678984852657292729442320225088289219997451756496370748928725697137288392659339084874489791958162824363011785573313243274936721408457072293966293209497993446443114398411391722576410495807293649850139464716187607702620222036640554259983587748413935099869953386552999084969782562205159824292039564218559495081091553699845635325016451809139389089660798899143869040436110584598743676530128423280325110646536070398121543419987576808345940483730272119233418115560304990461482026462633542151058309244054394753367099724853680113075220594807929731202316910072551470336827261380083050407081544443979755861678346629091887977751128715411850197274774954306393098820699758727516601748431836475824377081618067694827632564134364656769009414901293702196530830866817935403077003624494438197395974550258424959565602858678837774199622858105784938931502711231032465367325916032877758651216460558448757962928074115899281743520068784114338217626003193908302798145697782432078229244600398424639946892294683590732227815544713758980220669280420581112684200138571119430078059137498430989230286499610038581816374541517601102821182021693201301226064695883635663078601709735890855091511300183844351479002248683931114469126303157236157204085560685190640330927902985760218399320153610025417249916670883074295979266729695548615530455832406404627492820557200293369755706746517776013420716181614395392043704503124157774026207275146099893141503184855446505343334065999232041494371449937792588342419407440045101120109186672187618320057885797602913379338856724456539031141311093104665703809166615004001852536741366353529818048176451914675677296185669466836282321019619660187724405026119368100971629775936094651365828256981213196352866705932199241905371124626642536461688876726628407612798493847628522444474597155308777170253670156082768933956649542052251846364674419982973676517260507289320340391265158544090673188530705765174721802175634707826563930212811766270228548237050196804173771142129527463771430865009790450353264229163107180518485610146616801828253555551800441199475178403168582879726638123994053334512515091015658799899176329772208989310501596315864346203388297335456951951286821076288319015202105725226422641958727922644972505878192568932841137740166467094434925994034418637158752645975480596785262370860017688976960334462772872742978251164772088116696705221535800443028875055142291715570502574843995153855529869952547163650617849767257476292903008239210220138185951882025510332674774141648362253465256361275121370030167276916216045574661379191509899503106750947687011831019320515484907546545310368721990220071808263154740959793973038881739451414280682592728468457837379108640198885558079196932193068592241309979409327830270872388050811150993823262203529575547960)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [93547390017165154511184233080716048492023201581132,3451289524820274768001157533830104179279059069803358507859190896969805,6277859074216894041409450780248732754373824179197799352539,51428221628782112010987230372448663634764577768426691792390391,93547390017166484225977668824960734368485929306546,421299991607440132158209383317213635648028670843188639605544634814,742385842656608181912632990047452905985171362455407052,3451289535868096439886109901217968476678429924479464562900924111964628,421299991607440132158209383317213635648006910178435477316031138280,1897366485214460476240851547468992259102125467661405651662568729405017110969338357,1897366487754774934217463370169504291869882352456452749635987716546945046335638015]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 10526097881133413683717453625981501363756840030984785566488007797981820076696182507411958106097871697605694071919165698889456403214447676010245001712898010690214111939937585570917650211769963663087835827153858734312888629882531807201127742302684546285176506786645335257210808578677878304867213553622729848606460463377151942700220465824973577310355975489776884455176811117479881490169803036336514650061135394454215868390858092911565933708640808865222206970239973656347238018118382806291968749922290878274470123247904269724686417941310169508273569917546904293259310618448730179639563991434248819698585283800126085113255923642229415128151749608457164917126840744486215099855174025954426844323332912081173193115267981869464667511707636104208162697467674296685473118475784204119567792484644039476965183582148065533473678934610431213786319939283622248234471969157041319374224609073352870576824842832004968448036999660091810345033948356080292546997792470083816258329750583561080145094442676716747332621223569561613763292776830322433656251134237898951876618922812200401641042398475897421431752513073111795194233889805364218228654783115495282529780242758835675954801299910385091660374214131062922344160826035529354120374580807993197334887573684190492837392539482758677217385754827445048292147702388712719778753267974577192114920479986964951969118984974871845963982099745424869770126860731806967629447887220415675757492737774122742271969109947732705940545915823947370258398273143708039252947828991367286640587392876098975384972160967778363431012408345305849870696664192597269422218187621605890367853343986548049720338500376220980083508993163345771608580125223800806495718816697328370304932420676755346042015878736043571930452874092467321897004171571989103378547102310137882099311748956802954980669155088565500288625803091223953679526862898528262422504450668819058540642564677279613060047604343546910456215298475640204125475153172071316405058365442459996527338570641674196961660840435674964993489079596336690247990704388570273903553132034678882943086904320021432657076987634270693116607316852159044965078954281485373226088800688928778248686075016038711127101971829422695303083891438146628097013278719379296612806496642598789401584349610012888431039937801297136296559425282157301933168364094985547167107189270883262037772889242783592370764011594338436296659396927595909895403878824214844757982051872584173868376424407493259292323878237218785671324675967974226237414998657847670779273747008633774069240786009016889555689527676971178178482251078916509395796948413682031618943409504513693947165162186015327983219289424824559316472035389741649762138503989754967510522935462454815260251849453802527389829407926216069952968349821348075951507195211064635774498214947361248521310068846365658164943032277068755775120873625453008100705699472717238577595473053)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1393964737909513034093145028959453828533022]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 287 s29 18944 (Replay.Compact.unpack 287 18944 129363314018035056102562052951420084352216425343220694276818125426098225140833856575368800750123486886708542124275883338126500892466758193653364185901993226414228220849328045411715905273135823604255155443114375455090784608128943417758791841623627247530714266972885965725130483361562946924554089963608537508997903826777652055847046644511757831034809746820223581998281407398429905997887247675342723459293386349911237826683920055091042454123267028450572243124157836540278214881181064740435513467007712222673845364772173768664906469911105690218286122814544134524969213660812059409369682476776651832315354498828134130722559647449680450186147014455475242556199980305222888779953728976740962379731674826427392801325203412711977427762724773276475019813911717840655895497446889506773192745991798535289637262955094808803057434381427977156707039424533283943695994586986828501455566524936782686122016101610076791834903593314753465483849699062096701084718707124376539535050004981445351381313636017774960119179753047663443779811499667155676671416382740048619954984581214779881019657074427888693213070613918695456552435200263790082577751639016191812485942456889370422733531875992617564711413724966026169484417328657527511877548152233027549199096876801486043842936828272352592664917982020382498733515916061563237417729501047176071050766805926418384046953033978921607089642023973977767891937982722894659031842909930508638790022366256373136785577264972856201405843837880349926012645182480150089961368735554485952447534728132484710581851719920035821807490465998370955721986513710762833435244792766048838466451129236253427720047925441035491874574071355818104056539906980)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 130266100391980719864471543690093437020388644950017347642173570375545752911872 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19230
  rw [show get s30 19230 = 130266100391980719864471543690093437020388644950017347642173570375545752911872 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (130266100391980719864471543690093437020388644950017347642173570375545752911872 : Nat).testBit i → i=53 ∨ i=120 ∨ i=156 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=253 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (130266100391980719864471543690093437020388644950017347642173570375545752911872 : Nat) < 2^k := lt_of_lt_of_le (show (130266100391980719864471543690093437020388644950017347642173570375545752911872 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (130266100391980719864471543690093437020388644950017347642173570375545752911872 : Nat).testBit i.val → i.val=53 ∨ i.val=120 ∨ i.val=156 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=253 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
